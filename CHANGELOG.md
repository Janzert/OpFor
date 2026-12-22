# Changelog

Notable changes to OpFor. Releases since 2026 are tagged with their date
(`v2026.10.6`). Before that, each year's Arimaa Computer Championship
version is tagged `ArimaaCC_<year>`. Entries up to 2012 are a summary
drawn from the commit history.

## Unreleased

- **Changed:** new defaults for the tuned evaluation values, from a
  third 2,000-iteration SPSA run (32,000 games at 1s/move) of the 129
  values, the first under HarLog material: 123 of them changed, most only
  a little. The largest moves are the weak-rabbit weight (`eval_rweak`
  -0.53 to -0.40), pieces on traps (`eval_ontrap` 0.29 to 0.33), the
  trap terms (`eval_static_otrap` 0.67 to 0.72), piece strength
  (`eval_pstrength` 216.5 to 203.5) and the goal estimate's values for
  the other side (`tune_goal_est_3` to `_5`). Against the run's start,
  +53.5 Elo [+28.6, +79.0] over 721 games (passed SPRT [0, 10]). The run
  also tuned experimental lead and phase factors on the evaluation's
  terms, which aren't part of OpFor; with them at 0 the values played
  even with them (-0.9 Elo [-13.1, +11.3] over 3,108 games). The new
  build with no options searches as the run's build with the tuned
  values set by option and the factors at 0: fixed-depth comparison 200
  of 200 positions identical.
- **Changed:** material is valued by HarLog (bot_Sharp's formula)
  instead of FAME, with its constants fitted to how a Clew net values
  material (Q 4.85 and G 0.44 instead of the published 1.4475 and
  0.6314), at 360 eval units a rabbit, the scale where it best matches
  FAME's scores. +101 Elo [+50, +157] over 198 games against FAME
  (passed SPRT [0, 20]), and against Sharp capped at depth 4 -99
  [-128, -71] where FAME scored -171 [-205, -141] (600 games each).
  HarLog with the published constants was no better than FAME (-7 Elo
  [-28, +14] over 1051 games, failed SPRT [0, 20]). `eval_material
  fame` restores FAME; `eval_harlog_scale`, `eval_harlog_q` and
  `eval_harlog_g` set HarLog's scale and constants.

- **Changed:** the `tcsetup` time control option is accepted without a
  warning. OpFor doesn't search its setup, so it ignores the value.
- **Fixed:** the warning about an unrecognized option is no longer
  followed by a blank line, which AEI 1.5.0 and earlier can fail on when
  it comes before `readyok`.
- **Changed:** setup book 2. Book 1's setups were refit on about 37,000
  self-play games, and those with a horse, camel or elephant on the back
  row dropped, leaving 186 gold setups, equally likely, and 27 silver,
  weighted more evenly. +8.1 Elo [-16.4, +32.6] over 774 games against
  book 1 (passed SPRT [-25, -5]).
- **Changed:** the time left unsearched at the end of a move is now 11
  seconds or half the move time plus starting reserve, whichever is
  less, scaled toward 1 second by the share of unused move time that is
  lost instead of going to the reserve (`tcpercent` below 100): at 0%
  it's 1 second at any control. It was always 11 seconds, so with 11
  seconds or less a move and no reserve OpFor moved after one 0.1 s
  search slice, and up to 22 seconds it searched less than half the
  move. Controls at 100% with 22 seconds or more of move time plus
  reserve play as before. 47–0 against the previous build at 5s/0s/0%,
  all by goal (passed SPRT [0, 10]).
- **Added:** `tc_safety_margin`, the time in seconds to leave unsearched
  at the end of a move. Below zero (the default) uses the rule above.

## 2026.11.8 (2026-11-08)

- **Changed:** new defaults for the tuned evaluation values, from a
  second 2,000-iteration SPSA run (32,000 games at 1s/move) of 129
  values, starting from the previous defaults with everything below:
  118 of them changed, most only a little. The largest moves are piece
  strength's weight (`eval_pstrength` 237.9 to 216.5), the rabbit
  strength values of horses and camels (`tune_rs_pieceval_4` and `_5`,
  148 to 139 and 194 to 181) and the trap terms (`eval_static_otrap`
  0.57 to 0.67, `eval_ontrap` 0.22 to 0.29). Against the run's start,
  +24.3 Elo [+8.5, +40.2] over 1,805 games (passed SPRT [0, 10]). The
  new build with no options searches as the run's build with the tuned
  values set by option: fixed-depth comparison 200 of 200 positions
  identical.
- **Added:** `tools/spsa_spec.py`, which writes an SPSA tuning run of the
  `tune_*` and `eval_*` options for howdah-tourney, starting from a
  commit's defaults.
- **Added:** `tune_root_margin_scale`, one factor on all the root search's
  reduction margins for tuning. Its default of 1 leaves play unchanged.
- **Removed:** the frozen pieces eval term, with its options
  `eval_frozen`, `tune_frozen_penalty_1` to `_5`,
  `tune_frozen_pop_level_0` to `_4` and
  `tune_frozen_pop_level_shape_0` and `_1`. Tuning had taken its weight
  to about 0, since piece strength already counts frozen pieces. Other
  eval terms still use frozen pieces, so `tune_frozen_holder_div` and
  `tune_frozen_per` stay. +7.3 Elo [-5.5, +20.1] over 2865 games
  (passed SPRT [-10, 0]).
- **Fixed:** the move went out at least 0.2 s after the search ended,
  which at 1s/move cost a fifth of the clock with nothing searching.
  Stopping the search threads waited 200 ms a check; it now waits 1 ms.
  `stop` takes about 0.05 s, not 0.2 to 0.3 s.
- **Changed:** setups now come from a built-in book of 200 gold setups,
  equally likely, and 30 silver ones, weighted, each played as written
  or mirrored. They were chosen from 304 candidates per colour by about
  3,500 self-play games. The old formations gave 18 setups per side.
  Against them, +13.2 Elo [-13.7, +40.4] over 630 games (passed SPRT
  [-25, -5]), and about +29 Elo [-20, +78] against bot_Sharp at depth 4.
- **Added:** option `setup_book`, a file of weighted setups to pick from
  at random, each played as written or mirrored. `setup_rabbits` or
  `setup_random_minor` go back to the old formations.
- **Fixed:** the search now knows a move can't reach the same position
  a third time. Only moves at the root were checked, so it could count
  on either side playing such a move later in a line. Undecided in
  its match test, +3.1 Elo [-6.6, +12.9] over 4889 games, and kept
  since it makes the search follow the rules.
- **Fixed:** two blockade penalty errors that made the mobility score
  depend on where pieces stood in bit order, so a position and its
  mirror could score differently. A blockader on a trap with no piece
  of the blockaded side beside it divided the blockader penalty counted
  so far by `blockader_trap_div`, so blockaders counted before it were
  divided too and those after it weren't. And when two pieces of the
  same type (two horses, say) shared blockaders, the first in bit order
  was charged with all of them and the other with none; they now both
  count them, while a blockader already charged to a stronger type
  still isn't counted again.
- **Changed:** option `blockader_trap_div` is replaced by
  `blockader_trap_own_mul` (1.0), which scales such a trap blockader's
  own share of the blockader penalty, and `blockader_trap_total_mul`
  (0.139537, one over the old divisor), which scales the blockade's
  whole blockader penalty once for each such blockader, after all of
  them are counted. The defaults are the order-independent version
  closest to the old behaviour. 5046 games against the build before at
  1s/30s/100/0/100t: +7.3 Elo [-2.2, +16.8].
- **Added:** eval term `eval_goalest` (weight 1, on by default) for
  goals more than a turn away; it gained about 80 Elo in self-play at
  1s/30s. It scores each side's nearest rabbit by a bitmap estimate of
  its goal distance (from bot_Sharp: own pieces stepping aside, enemies
  pushed, squares where it would freeze; up to 8 steps), with values
  `tune_goal_est_0` to `_5`, fitted to bot_Sharp's scores. These are for
  a turn start: mid-turn the side to move counts the steps it has taken
  as part of the distance, and the other side's values move toward the
  side to move's as the turn's steps run out.
- **Fixed:** the goal threat term rounded gold's threat down before
  adding silver's, so a position and its colour mirror could differ by
  one point before weighting (about three after). The term is now
  summed and returned unrounded.
- **Added:** option `now_victim_per`, the share of a piece the static
  capture threat counts when the side to move can finish the capture
  this turn. It had shared `max_victim_per`, the cap for all other
  threats, and keeps its value (0.886), so play is unchanged until a
  tuning run moves it.
- **Fixed:** the score `check_eval` logs left the goal threat term
  unweighted, so it differed from the score the search uses. Play is
  unchanged.
- **Fixed:** the hostage penalty jumped by about 20% as the power
  around the hostage crossed zero, and was largest where the two sides'
  power balanced. With its own side's power the multiplier ran from 1
  down to about 0.9, but any power on the other side's half gave the
  flat `hostage_power_mul` (0.794), so a hostage surrounded by enemy
  power counted less than a contested one. The multiplier now falls
  steadily as the hostage's side has more of the power: it is
  `hostage_power_mul` with the other side's power at the clamp (most
  hostages, since a stronger holder alone usually reaches it), and
  goes down by up to the new `hostage_power_slope` (0.1) of that as
  the power moves to the hostage's side. Hostages with friendly power
  nearby get a smaller penalty than before.
- **Fixed:** frozen pieces exerted more power as silver than as gold.
  Their value was cut to an eighth with an arithmetic shift, which
  rounds down, so a frozen gold camel counted 3 and a silver one -4. It
  now rounds toward zero for both. Piece strength, and through it the
  hostage multiplier above, no longer depends on colour.
  Test of both fixes together, with an earlier form of the hostage
  multiplier (continuous, but still largest at balanced power), against
  the build before them at 1s/30s/100/0/100t: +19.9 Elo [+6.3, +33.6]
  (95%), SPRT [0, 10] passed after 1292 pairs (LLR 3.07). The form
  above, against that earlier one: +19.9 Elo [+6.5, +33.4] (95%), SPRT
  [0, 10] passed after 1291 pairs (LLR 3.20).
- **Fixed:** more false goals in the goal search, at any point in a
  turn. A rabbit was sent past a piece on a trap that kept it unfrozen
  beside the goal, when the rabbit's first step was what left that piece
  unsupported and captured. A piece on the square behind the goal could
  push an enemy off a trap and follow it there, to be captured, and was
  still counted as keeping the rabbit unfrozen. Rabbits counted as
  stepping backward to unfreeze another piece (two places), which they
  can't. And with friendly pieces on the goal square and the one behind
  it, a rabbit beside them was checked for support where it stood
  instead of on the square behind the goal, where it has to stop. Most
  of these marked a wrong goal square for the goal threat term; some
  gave a false shortest goal, for the side waiting in game positions.
- **Fixed:** the rest of the goal search's false goals found by
  checking it against a search of every step, most of them goal squares
  marked 4 that can't be reached or 3 that take 4. A pending pull could
  drag the goal square piece beside the rabbit and freeze it, take an
  enemy rabbit for the freezer, or pull a trap's holder onto the back
  square. A lone guard beside the back square could be on a trap with
  the moving rabbit as its only support (three more places), an
  unfreezer could step onto the goal square or take the goal square
  piece's only way out, and capturing a piece on a trap was counted as
  unfreezing a rabbit that another piece still froze.
- **Fixed:** missed goals. Pulling an enemy rabbit off the back square
  captures a freezer on a trap that it alone supported, in 3 with a
  pending pull or in 4. A friendly piece can make room for the puller
  beside an enemy on the goal square. And with a friendly piece on the
  goal square, a piece can push an enemy off a square beside the rabbit
  and stand there to keep it unfrozen while the goal square piece steps
  aside.
  These three entries together change play very little: against
  2026.10.26 at 1s/move with a 100-turn limit, SPRT [0, 10], −1.7 Elo
  [−11.1, +7.7] over 5,274 games (failed: no gain of 10 Elo, and no
  measurable loss either).
- **Changed:** less memory in a process that plays many games. The
  pools of positions and step lists kept the largest root move list the
  process had ever built, at about 1.3 KB a move, so memory rose with
  each new record (from about 120 to about 400 MB over some 2,000 games
  at hash 64 in a tuning run). Step lists now start with room for 8
  steps instead of 32, and after each timed search the pools keep only
  a small reserve before the collection. A root costs about 0.8 KB a
  move, and over 200 test positions searched in one process the memory
  after the busiest one fell from 272 MB to 145 MB. Play and speed are
  unchanged: fixed-depth comparison 200 of 200 positions identical, both
  in a fresh process each and all in one process, and the same time over
  4 side-by-side rounds of 212 searches.

## 2026.10.26 (2026-10-26)

- **Changed:** the evaluation's tuned values are the defaults. 127 values
  (the 17 `eval_*` weights and 110 `tune_*` values, 107 of them changed)
  come from an SPSA run of 2,000 iterations of 8 game pairs (32,000
  games, at 1s/move with a 100-turn limit), started from weights fitted
  to bot_Sharp's scores of game positions. The largest changes: the
  rabbit terms (`rwall` 1 → 3.9, `rhome` 3 → 7.2, and `rweak` 1 → −0.57, which
  turns the small penalty for rabbits off their home rank into a bonus), `map_e` 2 → 6.0,
  piece strength 48 times its old weight (it contributed almost nothing
  before), strong rabbits worth about a third as much, and the frozen
  pieces term at about 0. Tests at the same time control, SPRT [0, 10]:
  against the starting weights +231.9 Elo [+168.5, +312.7] (120 games),
  against the old defaults +178.2 Elo [+122.6, +243.8] (144 games), both
  passed. Both are self-play against close relatives, which overstates
  the gain, and both stopped early. The new defaults search exactly as
  the old build with the tuned values set by option: fixed-depth
  comparison 200 of 200 positions identical.

- **Fixed:** a crash in positions with more than 80 possible captures
  for one side. The capture generator kept them in a fixed array of 80
  with no bounds check, and the 81st overwrote the generator's position,
  so the search segfaulted. It happened once in about 31,000 tuning
  games. The array now holds 256 and drops any beyond that. Play is
  unchanged otherwise: fixed-depth comparison 200 of 200 positions
  identical.

- **Changed:** the evaluation computes in 64-bit floats (`double`)
  instead of `real`, which is 80-bit x87 on Linux x86-64 but already
  64-bit on Windows. Linux and Windows builds now search identically
  (they disagreed on a small share of eval terms that truncate to a
  whole number), and the Linux build searches about 30% more nodes per
  second. The Windows build is unchanged: fixed-depth comparison 200 of
  200 positions identical at depth 6. On Linux the same comparison gives
  the same best move, score and PV in all 200, with node counts that
  differ in 20.

- **Added:** `tools/bench.py`, a benchmark that measures a machine's
  nodes per second on a fixed set of positions and depths. It needs
  only Python 3 and a bot_opfor binary.

- **Added:** about 250 of the evaluation's and search's constants can
  be set by AEI `setoption`, as `tune_<name>` or `tune_<name>_<i>` for a
  table entry (`source/tunables.d` lists them), for automatic tuning.
  Tables kept for both colours are set as gold's half and mirrored, so a
  tuned set stays symmetric. Most tables can also be reshaped as a whole
  by two to four `tune_<table>_shape_<k>` values (56 in all): an added
  curve by rank for the rabbit tables, a factor that changes how fast
  the decaying tables fall off (never below zero, so no shape flips an
  entry's sign). With nothing set OpFor plays as before:
  fixed-depth comparison 200 of 200 positions identical at depth 6, and
  the same speed.

- **Changed:** the goal-threat term counts 2.8 times as much (the
  `eval_goal` option, which defaulted to 1). Fitting the evaluation's
  weights to the results of 7.7 million positions from engine and
  arimaa.com games put it at 2.7 to 3 times its old value every way the
  fit was set up, so the threat of a rabbit reaching goal next turn was
  badly undervalued. Test: 765 games of 2.8 (set by the option) against
  the default, at 1s/move and a 100-turn limit: +51.3 Elo [+26.6,
  +76.6] (95%), SPRT [0, 10] passed after 382 pairs (LLR 2.95).

- **Fixed:** the goal search reported goals that don't exist and missed
  some that do. Most of the false ones came from finishing a pull with
  the piece that last stepped: the pulled piece could land on the goal
  square or on the square the rabbit had to cross, a rabbit could be
  sent through an occupied square or step while frozen by another piece,
  a pull onto a trap counted as unfreezing the rabbit while another
  piece still froze it, a pull could take the only square the piece on
  the goal square could step aside to, and a piece of equal strength
  counted as able to pull. With 3 steps left, these made the
  evaluation score a win that wasn't there. At any point in a turn, a
  check of whether a piece would be frozen beside the goal compared the
  wrong square and always passed, and moving an enemy rabbit away
  counted as unfreezing a rabbit. Missed: when the only piece freezing a
  rabbit was the one on the goal square ahead of it, pulling that piece
  aside wasn't seen to free the rabbit, so a goal in 3 came out as 4 or
  as none, and some goals in 4 as none. Checked against a search of
  every step on 470,000 turn starts from games, each in both colours:
  with a pull pending, false wins for the side to move fell from 338 of
  158,276 checks to 6, and at the start of a turn, missed goals for the
  side not to move fell from 44 of 940,038 to 6. At depth 6, 185 of 200
  comparison positions are identical, the rest differing in node counts
  only. Test: 5537 games against the build before, at 1s/move and a
  100-turn limit: +8.4 Elo [−0.6, +17.4] (95%), SPRT [0, 10] undecided
  at its 3000-pair cap (LLR 1.63). 144 of the games repeat earlier ones,
  so the error bars are somewhat too narrow.
- **Fixed:** four search errors. The quiescence search played on at
  the start of a turn when the opponent's rabbit was already on goal,
  so it could "save" a lost game by pulling the rabbit back. A late
  move reduction's full-depth re-search used the reduced search's
  value as its lower bound, which can leave an empty or inverted
  window; it now uses the node's own window, as does a principal
  variation re-search when the null-window search already reached
  beta. The null-move search ignored an abort (it checked the wrong
  variable), and inside it the opponent could play a move that changes
  nothing. Fixed-depth comparison: 192 of 200 positions identical at
  depth 6, the rest differing in node counts only; at depth 8, 21 of
  40 differ in node counts, 8% less time in all. Test: 2465 games
  against the build before, at 1s/move and a 100-turn limit: +18.6 Elo
  [+5.3, +32.0] (95%), SPRT [0, 10] passed (LLR 2.95).

- **Fixed:** the bonus for a strong advanced rabbit was all or nothing.
  Its share of support was an integer division, so it was 0 unless the
  rabbit had full support, and then 1; it now grows with the support as
  intended. The rabbit square table also gave c3 (and silver's f6) 0.13
  where its mirror has 0.14, so the term changed when the board was
  mirrored; it no longer does. Over the game positions of a 6000-game
  test the rabbit term changed in 38.8%, by a median of 21 points (90th
  percentile 137). Test: 4452 games against the build before, at
  1s/move and a 100-turn limit: +5.5 Elo [−4.9, +15.9] (95%), SPRT
  [0, 10] undecided (LLR 0.16), stopped once it had under a 5% chance
  of deciding within 3000 pairs.
- **Fixed:** a rare crash while reporting the principal variation
  during a search (the default multithreaded engine). The report walks
  the hash table while the search thread writes it, and read each
  entry's best step twice, so it could check one step and use another
  and then fail on an impossible move ("Piece disappeared without being
  trapped"). It happened once in 6000 test games. Each entry is now
  read once. Play is unchanged (fixed-depth comparison: 200 of 200
  positions identical).
- **Fixed:** the capture-threat eval's choice of its three victims. A
  victim could be counted twice, its traps could stay with another
  victim after a reorder, and ties between equal victims went to
  whichever capture was found first, so a frozen victim or one with
  several traps could lose its place and the score changed when the
  board was mirrored. The reduction for several victims sharing one
  trap never applied, since the traps used were never recorded; it does
  now. Each victim is now counted once with all its traps, and ties go
  to the victim that scores more. Over the game positions of a
  6000-game test the opponent's threats changed in 10.6% and the side
  to move's in 6.7%, by a median of 30 and 22 points. Test: 6000 games
  against the build before, at 1s/move and a 100-turn limit: +3.9 Elo
  [−4.8, +12.7] (95%), SPRT [0, 10] undecided at 3000 pairs (LLR −0.53).
- **Fixed:** the goal-threat eval counted the goal squares it found as
  one threat or two depending on which side of the board they were on.
  Its two defence sectors (files a to e and d to h) overlap on d and e,
  and the first sector claimed those files, so goal squares b to e made
  one threat but their mirror d to g made two, which halves the defence
  allowance (one position scored +128, its mirror −376). Two threats now
  needs goal squares on both sides of d/e. Over the game positions of a
  6000-game test the term changed in 0.48%, by a median of 215 points.
  Test: 1102 games against the build before, at 1s/move and a 100-turn
  limit: −28.4 Elo [−49.3, −7.8] (95%), SPRT [0, 10] rejected after 551
  pairs (LLR −3.02). Kept as a correct fix, to be balanced by retuning
  the eval weights: the old count's extra threats seem to have made goal
  threats stronger, and that helped.
- **Changed:** the quiescence search now goes 4 steps beyond its first
  step (the `eval_qdepth` option, which had defaulted to 0 since 2008, so
  it could never finish a capture), and only its first step searches
  every step when the opponent threatens a goal; deeper it looks at
  captures and evasions only. Test: 655 games against the build before,
  at 1s/move and a 100-turn limit: +60.1 Elo [+33.4, +87.5] (95%), SPRT
  [0, 10] passed after 325 pairs (LLR 2.98). Without the second part,
  depth 4 lost 59 Elo and depth 8 212, from searching every step at
  every level; with it, depth 8 lost 41.6 Elo [−66.8, −16.9] to depth 4.
- **Fixed:** after a score-cache hit the quiescence search chose between
  captures and every step from the goal search of whatever position was
  evaluated last. The cache now keeps each position's shortest goals.
- **Fixed:** the penalty for pieces standing on traps counted only the
  last occupied trap (in square order, from h1 up) instead of adding up
  every one, so with two or more trap squares occupied it depended on
  which trap came last. Test: 4563 games against the build before, at
  1s/move and a 100-turn limit: −2.9 Elo [−12.9, +7.1] (95%), SPRT
  [0, 10] rejected after 2281 pairs (LLR −3.01). Kept as a correct fix
  with no measurable effect; the weight was tuned around the old
  behaviour.
- **Fixed:** the goal search for the side not to move could finish a
  pull with the piece the side to move had just stepped, which only the
  side to move can do. Mid-turn, this gave gold (and silver, mid-push)
  phantom goal threats
  (silver's step c8-b8 beside a gold rabbit on d7 made a goal "in 2"),
  which fed the goal-threat eval, the PV goal extension and the
  quiescence search's choice of steps. That side's goal search now
  ignores the last step. A shift by 64 when there was no last step,
  which made h1 look like the last step's square, is gone too.
  Test: 6000 games against the build before, at 1s/move and a 100-turn
  limit: +2.0 Elo [−6.8, +10.7] (95%), SPRT [0, 10] undecided at 3000
  pairs (LLR −1.52).
- **Fixed:** the blockade term's "even blockader" factor used the gold
  piece of the same rank for both sides, so for gold equal-rank
  blockers never counted as even and were counted as weak ones instead.
  It now uses the enemy piece of the same rank. Test: 8000 games against
  the build before, at 1s/move: +3.8 Elo [−3.8, +11.4] (95%), SPRT
  [0, 10] undecided at 4000 pairs (LLR −0.79).
- **Fixed:** memory no longer grows with every move under a time
  control. Garbage collection has been off during timed games since
  2008, to keep collection pauses out of the search, so a process
  reused for many games (as in engine test runs) grew by about 60 MB a
  game, without limit. It now collects after each search, once the move
  is sent (about 0.01 s). A repeated `tcmove` no longer stacks
  `GC.disable` calls, which a later long `tcmove` couldn't undo.

## 2026.10.10 (2026-10-10)

- **Changed:** a `depth` only caps the search, as in Sharp. With a time
  control the search now ends at the depth or the clock, whichever
  comes first, and a fixed-depth search is one with no time control.
  Before, setting a depth turned the time control off (a deliberate
  choice since 2009).
- **Fixed:** `depth` 0 or less means no fixed depth, as AEI specifies.
  Only `infinite` did, and 0 searched to depth 4.
- **Fixed:** the bot quits when its input closes. A controller that died
  or exited without sending `quit` used to leave it running.
- The engine manifest (`engine.json`) is kept in the repository. The
  release workflow adds each release's version and downloads. It now
  lists the `depth` option.

## 2026.10.6 (2026-10-06)

The first release since 2011, ported to current D. Each release
publishes builds for Linux, Windows and macOS with an engine manifest
(`engine.json`, AEI's `ENGINE_MANIFEST.md`) that controllers can install
from.

- **Changed:** ported from D1 and Tango to D2, built with LDC (64-bit)
  and dub. At first the port's search results were identical to the
  last D1 build (`d1-final`); the fixes below then changed them.
- **Changed:** `stop`, `makemove` and `newgame` are handled within about
  a tenth of a second (0.2-0.3 s for the threaded engine's `stop`)
  rather than up to a second, since the search now runs in 0.1 s slices.
- **Fixed:** goal threat sectors for gold are shifted as 64-bit values.
  The D1 build's int shift by 40 gave gold a sector covering almost the
  whole board, so play changes in positions with goal threats.
- **Fixed:** the transposition table is sized by its real entry size, so
  `hash` sets the memory used.
- **Fixed:** evaluation constants are correctly rounded (DMD 1 misread
  16 decimal literals in their last bit).
- **Fixed:** a position with no legal moves gets a warning and an empty
  `bestmove` instead of a crash.
- **Fixed:** unrecognized options are reported (the check was inverted),
  socket input split mid-line is reassembled, and moves may have extra
  whitespace.
- **Fixed:** the threaded engine checks that PV steps are legal (only the
  reported PV was affected).
- **Fixed:** builds on Windows.
- Unit tests (unit-threaded) and a self-play test checked by pyrimaa,
  run by CI on Linux, Windows and macOS. The test tools (parseboard,
  the goal, trap and mobility fuzzers, eval_eval, handicaptest) build
  with dub.

## D1 final (`d1-final`, 2012-04-15)

The last D1/Tango commit, with no engine changes since the 2011
Championship version. It builds only as a 32-bit program
(`tools/build-opfor-d1.sh` in the development repo).

## 2011 Championship (`ArimaaCC_2011`, 2011-02-21)

- **Changed:** evaluation: more weight on static mobility, reworked
  hostage, blockade and rabbit strength terms, and fixes to the hostage
  evaluation. An opponent's goal is no longer scored as a forced goal.
- **Changed:** search: keeps searching when the current best move loses
  and there is time and another move left; search extensions get at
  least 5 seconds or a quarter of the time left. The goal defence search
  is back in the quiescence search.
- **Fixed:** a fixed-depth search with a time control also given still
  stopped at the time control's limit.
- `parseboard` shows the static evaluation, and `eval_eval` finds
  positions the static evaluation may misjudge.
- The search time is logged to a tenth of a second.

## 2010 Championship (`ArimaaCC_2010`, 2010-02-27)

- **Added:** root parallel search with threads (`--threads`, the default,
  or `--seq` for a single-threaded search). The root score
  is checked during the search, which restarts if it changes.
- **Changed:** ported to the Tango library. The old experimental bots
  were removed.
- **Changed:** AEI protocol version 1. The logged evaluation no longer
  uses its own AEI command.
- **Changed:** evaluation: mobility, blockades, hostages and frames
  unified into one mobility evaluation (with cat mobility and rabbit
  frames), with frame, hostage and on-trap values relative to the FAME
  score. The quiescence search goes full width under a goal threat.
- **Fixed:** two serious bugs in the static mobility evaluation, long
  positions with `g`/`w` for the side to move, time management with an
  uncapped reserve, random moves in forced wins in the threaded engine,
  and several threaded engine crashes.
- A README and the MIT license.

## 2009 Championship (`ArimaaCC_2009`, 2009-02-28)

- **Added:** a decision-tree static goal search, replacing the old one,
  with a fuzzer and a regression test script for it and the capture
  generator.
- **Added:** negascout, goal extensions, early beta pruning, capture
  evasion steps in the quiescence search, and pruning of moves made of
  unrelated steps.
- **Added:** a static evaluation cache, and evaluation of the strongest
  pieces' mobility, threats, threat area and strong blockaders.
- **Added:** AEI over stdio, now the default (the socket connection is
  an option), and a build script with a static build.
- **Changed:** a fixed-depth search doesn't use the time control.
- **Changed:** random setups prefer 99of9's over the standard setup over
  Fritzlein's; four forward rabbits are much rarer.
- **Changed:** losing moves go straight to a losing list, and when every
  move loses a second pass finds the longest loss.
- **Changed:** the tournament rules option was removed (they are used in
  every game), and garbage collection is off in live games.
- **Fixed:** many capture generator and goal search bugs, a memory leak
  of step lists, a node counter that overflowed after about 20 hours
  (now 64-bit), and an overflow in the killer moves past 24 steps deep.

## 2008 Championship (`ArimaaCC_2008`, 2008-03-01)

The first Championship version.

- **Added:** an alpha-beta search with a transposition table (probing four
  entries), history and killer move heuristics, late move reductions,
  root reductions for poor moves, a quiescence search over captures and
  goal threats, and a goal search.
- **Added:** an evaluation of material (FAME), trap control and
  safety, hostages and blockades, frames, mobility, piece and rabbit
  strength, and goal threats.
- **Added:** AEI over a socket: `setoption` (including `depth` and the
  time control), `stop`, pondering, time management, and `log` and
  `info` output. The server address and port can be given on the
  command line.
- **Added:** an in-memory opening book.

After the 2008 Championship: null move pruning, several setups with
random minor piece placement, target search times separate from the
time control (for postal games), and a handicap playout tool.

## Beginnings (2007)

Started in August 2007 as a board and move generator with random, UCB
and UCT bots, then an alpha-beta bot, `bot_ab`, renamed `bot_opfor` in
December 2007.
