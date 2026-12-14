# Online Resource 1. Lean proofs, computed trajectories and verification records

**Article**

A branching threshold for global convergence in rapid-equilibrium networks with two-step enzyme sharing

**Journal**

Journal of Mathematical Biology

**Author and corresponding author**

Chan Ho Park

Department of Chemistry, Sejong University, Seoul 05006, Republic of Korea

chanho@sju.ac.kr

## Contents

Lean proofs of the convergence criterion, the test at a given substrate total
and the fixed-load scarce-enzyme construction (Theorems 2.1–2.3). The archive includes
kernel comparison records, replay instructions and a SHA-256 manifest.

## Finite illustration

Run bash reproduce.sh from the extracted directory using Python 3.11 or later.
There are no third-party Python dependencies. This checks every archived file,
bounds both nonzero test signs by exact fractions on the full parameter box, and re-integrates the fixed example, and tests the reported step-halving bound at all sample times.
The code is for the stated parameters only. The figures do not estimate a
transition point or establish long-time behaviour.

In simulation/, trace.py uses explicit fourth-order Runge–Kutta with step 1/64 in scaled time,
64 bisections of the pair enzyme balance and the positive root of the singleton
quadratic. It tabulates the two solutions every quarter time unit in low.csv
and high.csv. The columns give scaled time tau = e c1 times physical time, normalized distance and the
two copies of (x,y,z). The starting first-site amounts differ from equilibrium
by opposite relative offsets 1/10000. The plotted distance is the sum of the
six absolute deviations divided by the conserved total for that run.
illustrate.py checks the saved grid and values.tex, allowing relative
distance error 0.001 for floating-point replay and 1e-10 times the larger of
one and the absolute value for each stored state. These are replay tolerances,
not error bounds. The curve ordinates in values.tex are log10(distance) + 12.
The two TikZ drawings are in module.tex and trajectories.tex.

For the worked example, r is bracketed by 4999/5000 and 1 at high load.
The rational calculation uses 0 <= e <= 1/100 in the algebraic extension.
Simulation uses e = 1/1000. The mass solve is bracketed by 0 and 1.
The plot uses the fixed loads 15 and 212. Shrinking the pools slows the clock.
Do not infer experimental timescales, periodicity or the asymptotic fate of
this particular trajectory from the plotted interval.

## Lean source and verification

In lean/ with Lean 4.36.0 and the pinned Mathlib dependencies, run lake build
and lake env lean AuditAxioms.lean. The source library retains its historical
Q5 namespace. The three theorem declarations are universal_iff (Q5Boundary),
graph_limits (Q5Graph), and scarce_switch (Q7Scarce) in CyclicDualPhos.Q5.Physical.
Q5PhysicalModel and Q5GraphModel define the physical solution and convergence.
The assurance is for rapid equilibrium only. The finite illustration and its sign calculation are separate from Lean.

ComparatorChallenges contains specifications with intentional placeholders.
The library never imports them. audit/comparisons.txt and audit/scarce.txt record separate Lean
and nanoda kernel comparisons, which the ordinary build does not repeat.
AXIOMS_REPORT.json lists the ten exported results. Propositional extensionality,
classical choice and quotient soundness are the only allowed axioms.
