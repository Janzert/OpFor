/// Tests of single static evaluation terms.
module eval_test;

import goalsearch;
import logging;
import position;
import staticeval;
import std.math : abs, isClose;
import trapmoves;
import unit_threaded.runner.attrs : Tags;

private StaticEval evaluator(string board, int steps = 4,
        Side side = Side.WHITE)
{
    StaticEval ev = new StaticEval(new Logger(), new GoalSearchDT(),
            new TrapGenerator());
    ev.pos = parse_short_str(side, steps, board);
    ev.material_values(population(ev.pos));
    ev.trap_safety();
    return ev;
}

@("piece on trap counts every occupied trap")
unittest
{
    // Gold cat on c3 and dog on f3, each with a rabbit beside it.
    enum both = "[r  e   r" ~ "        " ~ "        " ~ "        "
        ~ "        " ~ "  C  D  " ~ "  R  R  " ~ "   E    ]";
    enum mirror = "[r  e   r" ~ "        " ~ "        " ~ "        "
        ~ "        " ~ "  D  C  " ~ "  R  R  " ~ "   E    ]";
    enum cat_only = "[r  e   r" ~ "        " ~ "        " ~ "        "
        ~ "        " ~ "  C     " ~ "  R  R  " ~ "   E    ]";
    enum dog_only = "[r  e   r" ~ "        " ~ "        " ~ "        "
        ~ "        " ~ "     D  " ~ "  R  R  " ~ "   E    ]";
    int score = evaluator(both).on_trap();
    assert(score == evaluator(mirror).on_trap());
    assert(score < evaluator(cat_only).on_trap());
    assert(score < evaluator(dog_only).on_trap());
}

private double goal_threat(string board)
{
    StaticEval ev = evaluator(board, 3);
    ev.goals.set_start(ev.pos);
    ev.goals.find_goals();
    assert(ev.goals.shortest[Side.WHITE] == 4);
    assert(ev.goals.shortest[Side.BLACK] == 1);
    return ev.goal_threat();
}

@("goal threat doesn't depend on file order")
unittest
{
    // Gold can reach goal on d8 to f8, silver on b1 to e1. The file-flipped
    // board must score the same.
    enum board = "[e   M   " ~ "  H     " ~ "E       " ~ "  C R   "
        ~ "r      h" ~ "h     R " ~ "m r  R H" ~ "      R ]";
    enum mirror = "[   M   e" ~ "     H  " ~ "       E" ~ "   R C  "
        ~ "h      r" ~ " R     h" ~ "H R  r m" ~ " R      ]";
    assert(goal_threat(board) == goal_threat(mirror));
}

private double goal_threat(string board, int steps, Side side)
{
    StaticEval ev = evaluator(board, steps, side);
    ev.goals.set_start(ev.pos);
    ev.goals.find_goals();
    return ev.goal_threat();
}

@("goal threat doesn't depend on colour")
unittest
{
    // Both sides have a goal threat, gold's worth about 166 here and
    // silver's about 366. Adding them must give the same result whichever
    // is added first, so the colour-flipped board scores the exact
    // opposite.
    enum board = "[er    rr" ~ "m  R   d" ~ "   h    " ~ " H h Er "
        ~ " R      " ~ "    C   " ~ "r    H  " ~ "  D    M]";
    enum flipped = "[  d    m" ~ "R    h  " ~ "    c   " ~ " r      "
        ~ " h H eR " ~ "   H    " ~ "M  r   D" ~ "ER    RR]";
    double score = goal_threat(board, 2, Side.WHITE);
    assert(score < -150);
    assert(score == -goal_threat(flipped, 2, Side.BLACK));
}

private int capture_threat(string board)
{
    StaticEval ev = evaluator(board, 3, Side.BLACK);
    int pop = population(ev.pos);
    return ev.static_trap_eval(Side.WHITE, pop, ev.material_values(pop));
}

@("logged eval matches static eval")
unittest
{
    // The goal threat board above, where gold's goal threat counts.
    enum board = "[e   M   " ~ "  H     " ~ "E       " ~ "  C R   "
        ~ "r      h" ~ "h     R " ~ "m r  R H" ~ "      R ]";
    StaticEval ev = evaluator(board, 3);
    ev.goals.set_start(ev.pos);
    ev.goals.find_goals();
    assert(ev.goal_threat() != 0);
    Position pos = ev.pos;
    assert(ev.logged_eval(pos) == evaluator(board, 3).static_eval(pos));
}

@("capture threats don't depend on the order captures are found")
unittest
{
    // Gold threatens a silver horse and several silver rabbits, two of
    // them equally near capture. The frozen one must be among those
    // counted, whichever order they are found in.
    enum board = "[rE      " ~ "  Rh Re " ~ " R    Rr" ~ " mr H   "
        ~ "  h r  R" ~ "      Hr" ~ "   M   c" ~ "  D     ]";
    enum mirror = "[      Er" ~ " eR hR  " ~ "rR    R " ~ "   H rm "
        ~ "R  r h  " ~ "rH      " ~ "c   M   " ~ "     D  ]";
    int score = capture_threat(board);
    assert(score > 0);
    assert(score == capture_threat(mirror));
}

// It changes a tunable, so it runs apart from the other tests (tests/ut.d).
@("this turn's captures use their own weight")
@Tags("tunables")
unittest
{
    import tunables : NOW_VICTIM_PER;

    // Gold, to move with 4 steps, can push the silver cat on d3 into c3.
    enum board = "[       e" ~ "       r" ~ "        " ~ "        "
        ~ "        " ~ "   cD   " ~ "        " ~ "E      R]";
    int threat()
    {
        StaticEval ev = evaluator(board);
        int pop = population(ev.pos);
        return ev.static_trap_eval(Side.WHITE, pop, ev.material_values(pop));
    }
    double saved = NOW_VICTIM_PER;
    scope (exit) NOW_VICTIM_PER = saved;
    int base = threat();
    assert(base > 0);
    NOW_VICTIM_PER = saved * 2;
    int doubled = threat();
    assert(doubled >= 2 * base - 1 && doubled <= 2 * base + 1);
}

@("rabbit strength doesn't depend on file order")
unittest
{
    // A gold rabbit on c3 and its mirror on f3.
    enum board = "[e       " ~ "        " ~ "        " ~ "        "
        ~ "        " ~ "  R     " ~ "        " ~ "        ]";
    enum mirror = "[       e" ~ "        " ~ "        " ~ "        "
        ~ "        " ~ "     R  " ~ "        " ~ "        ]";
    assert(evaluator(board).rabbit_strength()
            == evaluator(mirror).rabbit_strength());
}

@("frozen piece power doesn't depend on colour")
unittest
{
    // A gold camel on d4 frozen by a silver elephant on e4, with a silver
    // horse on a8 far enough away that its power isn't clamped, and the
    // same with colours and ranks swapped.
    enum board = "[h      r" ~ "        " ~ "        " ~ "        "
        ~ "   Me   " ~ "        " ~ "        " ~ "       R]";
    enum flipped = "[       r" ~ "        " ~ "        " ~ "   mE   "
        ~ "        " ~ "        " ~ "        " ~ "H      R]";
    StaticEval ev = evaluator(board);
    assert(ev.pos.frozen != 0);
    assert(ev.piece_strength()
            == -evaluator(flipped, 4, Side.BLACK).piece_strength());
}

@("strong rabbit bonus grows with its support")
unittest
{
    // A gold rabbit on c6 with a gold cat behind it, close (c5) or one
    // square further (c4). Neither gives full support, so both get part
    // of the bonus, the closer cat more.
    enum close = "[        " ~ "        " ~ "  R     " ~ "  C     "
        ~ "        " ~ "        " ~ "        " ~ "       e]";
    enum far = "[        " ~ "        " ~ "  R     " ~ "        "
        ~ "  C     " ~ "        " ~ "        " ~ "       e]";
    StaticEval ev_close = evaluator(close);
    StaticEval ev_far = evaluator(far);
    ev_close.rweak_w = 0;
    ev_far.rweak_w = 0;
    double s_close = ev_close.rabbit_strength();
    double s_far = ev_far.rabbit_strength();
    assert(s_far > 0);
    assert(s_close > s_far);
}

private StaticEval goals_evaluator(string board, int steps = 4,
        Side side = Side.WHITE)
{
    StaticEval ev = evaluator(board, steps, side);
    ev.goals.set_start(ev.pos);
    ev.goals.find_goals();
    return ev;
}

// A gold rabbit alone on the a file, on a3 (5 steps from goal) or a1 (7),
// and the first's colour flip.
enum RABBIT_A3 = "[       r" ~ "        " ~ "        " ~ "        "
    ~ "        " ~ "R       " ~ "        " ~ "     e E]";
enum RABBIT_A3_FLIPPED = "[     E e" ~ "        " ~ "r       " ~ "        "
    ~ "        " ~ "        " ~ "        " ~ "       R]";
enum RABBIT_A1 = "[       r" ~ "        " ~ "        " ~ "        "
    ~ "        " ~ "        " ~ "        " ~ "R    e E]";

@("goal estimate grows as a rabbit nears goal and is colour symmetric")
unittest
{
    int a3 = goals_evaluator(RABBIT_A3).goal_estimate();
    assert(a3 > goals_evaluator(RABBIT_A1).goal_estimate());
    assert(goals_evaluator(RABBIT_A3_FLIPPED, 4, Side.BLACK).goal_estimate() == -a3);
}

@("goal estimate counts the steps taken this turn")
unittest
{
    int est(int steps, Side side)
    {
        return goals_evaluator(RABBIT_A3, steps, side).goal_estimate();
    }
    // Gold to move: the steps taken lengthen its rabbit's distance.
    assert(est(3, Side.WHITE) <= est(4, Side.WHITE));
    assert(est(2, Side.WHITE) < est(3, Side.WHITE));
    // Silver to move: gold's threat grows as silver's steps run out,
    // toward its value with gold to move.
    assert(est(4, Side.BLACK) < est(3, Side.BLACK));
    assert(est(3, Side.BLACK) < est(2, Side.BLACK));
    assert(est(2, Side.BLACK) < est(1, Side.BLACK));
    assert(est(1, Side.BLACK) < est(4, Side.WHITE));
}

@("logged eval matches static eval with the goal estimate")
unittest
{
    StaticEval plain = goals_evaluator(RABBIT_A3);
    Position pos = plain.pos;
    int score = plain.static_eval(pos);
    assert(goals_evaluator(RABBIT_A3).logged_eval(pos) == score);
    StaticEval off = goals_evaluator(RABBIT_A3);
    assert(off.set_option("eval_goalest", "0"));
    assert(score != off.static_eval(pos));
}

@("a blockader on a trap counts the same in any bit order")
unittest
{
    // The gold cat on g6 is blockaded, with a silver rabbit on the f6 trap
    // among its blockaders. In bit order the trap rabbit comes after the
    // blockaders on rank 5 here, and first in the colour flip, so it must
    // not matter when it's counted.
    enum board = "[h erEr  " ~ " r    H " ~ "     rC " ~ "d    rmh"
        ~ "M   D H " ~ "        " ~ "        " ~ "      R ]";
    enum flipped = "[      r " ~ "        " ~ "        " ~ "m   d h "
        ~ "D    RMH" ~ "     Rc " ~ " R    h " ~ "H EReR  ]";
    assert(evaluator(board, 1, Side.BLACK).mobility()
            == -evaluator(flipped, 1, Side.WHITE).mobility());
}

@("pieces of the same type share their blockaders")
unittest
{
    // The gold horses on e8 and f8 share blockaders. Which horse comes
    // first in bit order changes in the file flip, so it must not decide
    // which of them gets charged with the shared blockaders.
    enum board = "[  M HH  " ~ " r m e R" ~ "   h  C " ~ " ED     "
        ~ " R      " ~ "      R " ~ "   R  d " ~ "      h ]";
    enum mirror = "[  HH M  " ~ "R e m r " ~ " C  h   " ~ "     DE "
        ~ "      R " ~ " R      " ~ " d  R   " ~ " h      ]";
    assert(evaluator(board, 2, Side.BLACK).mobility()
            == evaluator(mirror, 2, Side.BLACK).mobility());
}

/// A population from gold's and silver's counts, rabbits to elephant.
int pop_of(int[6] gold, int[6] silver)
{
    int pop = 0;
    foreach (k; 0 .. 6)
    {
        pop = count2pop(pop, cast(Piece)(Piece.WRABBIT + k), gold[k]);
        pop = count2pop(pop, cast(Piece)(Piece.BRABBIT + k), silver[k]);
    }
    return pop;
}

@("HarLog matches bot_Sharp's formula")
unittest
{
    // At scale 100 the score is in centirabbits, as Sharp's
    // computeHarLogScore (which truncates each side's score: within 1).
    auto h = new HarLog(100);
    int[6] full = [8, 2, 2, 2, 1, 1];
    void check(int[6] g, int[6] s, int sharp)
    {
        int sc = h.score(pop_of(g, s));
        assert(sc - sharp <= 1 && sharp - sc <= 1);
        // and the same from silver's side
        int flipped = h.score(pop_of(s, g));
        assert(flipped + sc <= 1 && flipped + sc >= -1);
    }
    check(full, full, 0);
    check([8, 2, 2, 2, 0, 1], full, -648);
    check([5, 1, 2, 2, 1, 1], full, -490);
    check(full, [8, 2, 2, 2, 0, 0], 2062);
    check([1, 0, 0, 1, 0, 1], [2, 0, 1, 0, 1, 0], -175);
    // the last rabbit is worth Sharp's cap, 7 rabbits, more than having
    // one rabbit fewer would otherwise be
    int one = h.score(pop_of([1, 2, 2, 2, 1, 1], full));
    int none = h.score(pop_of([0, 2, 2, 2, 1, 1], full));
    assert(one - none > 650);
}

@("HarLog with the fitted constants is the default, and eval_material switches")
unittest
{
    StaticEval ev = goals_evaluator(RABBIT_A3);
    auto h = cast(HarLog) ev.fame;
    assert(h !is null && h.q == 4.85 && h.g == 0.44 && h.scale == 360);
    Position pos = ev.pos;
    int harlog = ev.static_eval(pos);
    assert(ev.set_option("eval_material", "fame"));
    assert(cast(FastFAME) ev.fame !is null);
    assert(ev.set_option("eval_material", "harlog"));
    assert(ev.static_eval(pos) == harlog);
}

@("eval_harlog_q and eval_harlog_g change HarLog's constants")
unittest
{
    int[6] full = [8, 2, 2, 2, 1, 1];
    int pop = pop_of([8, 2, 2, 2, 0, 1], full);
    assert(new HarLog(100, HarLog.Q, HarLog.G).score(pop) == new HarLog(100).score(pop));
    assert(new HarLog(100, 4.85, 0.44).score(pop) != new HarLog(100).score(pop));

    StaticEval ev = goals_evaluator(RABBIT_A3);
    assert(ev.set_option("eval_harlog_q", "4.85"));
    assert(ev.set_option("eval_harlog_g", "0.44"));
    assert(ev.set_option("eval_material", "harlog"));
    // Where real is double (Windows, macOS on ARM), parsing "4.85" can
    // land an ulp away from the literal.
    auto h = cast(HarLog) ev.fame;
    assert(h !is null && isClose(h.q, 4.85) && isClose(h.g, 0.44));
    assert(ev.set_option("eval_harlog_q", "5"));
    assert((cast(HarLog) ev.fame).q == 5);
}

@("lead and phase factors are off by default and scale each group")
unittest
{
    StaticEval ev = goals_evaluator(RABBIT_A3);
    Position pos = ev.pos;
    int plain = ev.static_eval(pos);
    assert(!ev.tapered);
    assert(ev.set_option("eval_material_phase", "0"));
    assert(!ev.tapered && ev.static_eval(pos) == plain);

    // phase only: every group times 1 + b * phase, so b = -1 everywhere
    // leaves pieces / 32 of the eval (up to each term's rounding)
    foreach (name; StaticEval.TAPER_NAMES)
        assert(ev.set_option("eval_" ~ name ~ "_phase", "-1"));
    assert(ev.tapered);
    int pieces = popcount(pos.placement[Side.WHITE] | pos.placement[Side.BLACK]);
    int scaled = ev.static_eval(pos);
    assert(abs(scaled - plain * pieces / 32.0) <= 16);
    foreach (name; StaticEval.TAPER_NAMES)
        assert(ev.set_option("eval_" ~ name ~ "_phase", "0"));
    assert(!ev.tapered && ev.static_eval(pos) == plain);

    // lead: material times 1 + a tanh(|material| / scale), so it moves
    // only where one side is ahead (gold by a cat here)
    enum CAT_UP = "[       r" ~ "        " ~ "        " ~ "        "
        ~ "        " ~ "R       " ~ "        " ~ " C   e E]";
    StaticEval up = goals_evaluator(CAT_UP);
    Position up_pos = up.pos;
    int up_plain = up.static_eval(up_pos);
    assert(up.set_option("eval_lead_scale", "1000"));
    assert(up.set_option("eval_material_lead", "-0.5"));
    assert(up.tapered);
    assert(up.static_eval(up_pos) < up_plain);
    assert(ev.set_option("eval_material_lead", "-0.5"));
    assert(ev.static_eval(pos) == plain); // equal material: no lead
    assert(!ev.set_option("eval_nosuch_lead", "1"));
    bool threw = false;
    try
        ev.set_option("eval_lead_scale", "0");
    catch (Exception)
        threw = true;
    assert(threw);
}
