# Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Verification](Verification.md)

This guide maps all 7 comparison targets in
[comparator.json](../comparator.json) and all 92 modules in the import closure
of [Solution.lean](../Solution.lean) (`Solution.lean` and 91 modules under
[`CylinderZ/`](../CylinderZ/)). Every public declaration lies in the
`CylinderZ` namespace. [Challenge.lean](../Challenge.lean) and
[CylinderZ/Statement.lean](../CylinderZ/Statement.lean) share their exact
public definition preamble from `namespace CylinderZ` through `Energy.blur`,
while [Solution.lean](../Solution.lean) imports no part of `Challenge.lean`.

## 1. Model specification and local operator calculus

* **Shared public definitions.**
  [`CylinderZ/Statement.lean`](../CylinderZ/Statement.lean) defines operator
  rotations (`rot`), commutators (`bracket`), bounded Borel ground-state
  representations (`Test`, `gate`, `wave`, `Energy`, `Energy.P`, `Energy.U`,
  `Energy.τ`, `Energy.ev`), lattice geometry (`Site`, `Direction`, `distZ`,
  `cols`, `box`, `inside`, `patch`, `hamiltonian`), plane and cylinder
  representations (`Sheet`, `Space`, `Sheet.Wrap`, `twist`, `World`),
  structural hypotheses (`Control`, `Window`, `World.Contiguous`,
  `World.coherence`, `Rules`), optical responses and infrared criteria (`ward`,
  `moment`, `Sheet.corr`, `Sheet.F`, `Sheet.kubo`, `Sheet.probe`,
  `Sheet.Longitudinal`, `Sheet.peierls`, `Sheet.UniformField`, `traceF`,
  `LinearBounds`, `BM3`, `BM4`, `EqualAxes`), and the six-fold compact time
  filter (`decay`, `mass`, `damp`, `roll`, `Energy.blur`).
* **Lattice geometry and finite-dimensional local algebras.**
  [`CylinderZ/Geometry.lean`](../CylinderZ/Geometry.lean) develops box
  monotonicity, triangle inequalities for `distZ`, `patch` monotonicity, and
  basic self-adjointness and norm bounds for `density` and `block`.
  [`CylinderZ/SpecOps.lean`](../CylinderZ/SpecOps.lean) shows that
  exponentials, local time evolutions, commutators, and iterated time averages
  stay inside finite-dimensional local star subalgebras, commutes with unital
  star homomorphisms (`map_experiment`), and proves disjoint commutation
  (`patch_comm`, `far_term`).

## 2. Finite-speed propagation and six-fold compact time filtering

* **Lieb–Robinson propagation and local Heisenberg approximation.**
  [`CylinderZ/Cone.lean`](../CylinderZ/Cone.lean) (adapting `Holsm/Cone.lean`
  and `Pinch/{Defs,Evolution,Range}.lean`) proves the distance-weighted
  Grönwall finite-speed commutator bound `ShortRange.cone`.
  [`CylinderZ/Dynamics.lean`](../CylinderZ/Dynamics.lean) (adapting
  `Holsm/Dynamics.lean`) collects unitary-conjugation and Duhamel intertwining
  identities. [`CylinderZ/Move.lean`](../CylinderZ/Move.lean) differentiates
  backwards-evolved local orbits (`Energy.localized`), while
  [`CylinderZ/LocalCone.lean`](../CylinderZ/LocalCone.lean) and
  [`CylinderZ/Localize.lean`](../CylinderZ/Localize.lean) apply
  `ShortRange.cone` to local anchor blocks (`Sheet.term_cone`) to derive the
  operator-norm time-cutoff bounds `Sheet.localize` and `Sheet.localize_mean`.
* **Spectral calculus and compact exponential time filter.**
  [`CylinderZ/Spectrum.lean`](../CylinderZ/Spectrum.lean),
  [`CylinderZ/Levels.lean`](../CylinderZ/Levels.lean), and
  [`CylinderZ/Order.lean`](../CylinderZ/Order.lean) establish properties of the
  bounded Borel calculus, truncated energy generators $K P_b$ (`Energy.D`),
  differentiability of $t \mapsto U(t) P_b$ (`Energy.hasDeriv_U_P`), and
  quadratic-form dominance (`Energy.dom_norm`, `Energy.low_pulse`).
  [`CylinderZ/Time.lean`](../CylinderZ/Time.lean),
  [`CylinderZ/Blur.lean`](../CylinderZ/Blur.lean),
  [`CylinderZ/Pulse.lean`](../CylinderZ/Pulse.lean), and
  [`CylinderZ/Link.lean`](../CylinderZ/Link.lean) analyze the exponential
  average $\beta_T$ (`damp`), its six-fold iteration $\mathcal{B}_T$ (`blur`),
  its Fourier multiplier $p_T(E)$ (`pulse`) satisfying
  $1 \le (1 + T^2 E^2) \lvert p_T(E) \rvert^2 \le 9$ (`pulse_bound`), and the
  ground-state action $\mathcal{B}_T(X) \Omega = p_T(K)^6 X \Omega$
  (`Energy.Orbit.vac`).
  [`CylinderZ/Corners.lean`](../CylinderZ/Corners.lean) proves integration by
  parts on energy-truncated blocks (`Energy.block_damp`) and the off-diagonal
  shell suppression
  $\lVert (P_b - P_a) \mathcal{B}_T(X) P_r \rVert \le (8 / (T a))^6 \lVert (P_b - P_a) X P_r \rVert$
  for $b \ge a \ge 2 r > 0$ (`Energy.Orbit.gap`).
* **Cylinder fourth moments and plane one-site transfer (`density_transfer`,
  `filtered_fourth`).**
  [`CylinderZ/Shells.lean`](../CylinderZ/Shells.lean) extends low-energy
  compression beyond $s_0$ (`Energy.enlarge`) and telescopes dyadic energy
  shells using strong exhaustion (`double_exhaust`, `Energy.Soft.column`).
  [`CylinderZ/Fourth.lean`](../CylinderZ/Fourth.lean) iterates the shell
  telescoping to bound $\lVert \mathcal{B}_T(X)^2 \Omega \rVert$ without
  eigenvalue counting (`Energy.Soft.square`).
  [`CylinderZ/Match.lean`](../CylinderZ/Match.lean) links plane and cylinder
  localized evolutions via `World.glue` (`World.sample_plane`,
  `World.sample_cyl`, `Control.compress_all`, `Control.fixed_norm`).
  [`CylinderZ/Low.lean`](../CylinderZ/Low.lean) transfers the one-site bound to
  the plane (`Control.plane_low`) and forces the full zero-energy projection
  $P_0 v_x = 0$ (`Sheet.Low.no_static`), proving `CylinderZ.density_transfer`.
  [`CylinderZ/FourthPanel.lean`](../CylinderZ/FourthPanel.lean) and
  [`CylinderZ/FourthSquare.lean`](../CylinderZ/FourthSquare.lean) specialize
  `Energy.Soft.square` to square panels (`World.Compressed.fourth_panel`) and
  general bounded area-normalized profiles, proving
  `CylinderZ.filtered_fourth`.

## 3. Real-space density kernels and uniform polynomial moments

* **Real-time commutator functionals and multiplier expansions.**
  [`CylinderZ/Signal.lean`](../CylinderZ/Signal.lean) introduces the real
  functional $\mathcal{I}(g) = \mathrm{Im}\,\langle u, q(g) v \rangle$ and
  compact-time tubes (`Signal`, `Tube`).
  [`CylinderZ/Resolvent.lean`](../CylinderZ/Resolvent.lean) iterates
  $r_T = (1 - e^{-1}) p_T + e^{-1} e^{\mathrm{i} T E} r_T$ to control
  $\mathrm{i} T W_T = r_T - r_{-T}$, while
  [`CylinderZ/Lamp.lean`](../CylinderZ/Lamp.lean) expresses
  $\mathrm{i} T L_T$ ($L_T(E) = 2 E \lvert p_T(E) \rvert^{12}$) in terms of
  time translates supported on $[-12 T, 12 T]$ (`lamp_id`, `Signal.ward_zero`,
  `Signal.lamp_zero`).
* **Rapid spatial decay and exact row-sum neutrality.**
  [`CylinderZ/Separation.lean`](../CylinderZ/Separation.lean) bounds
  $\mathcal{I}(e^{\mathrm{i} t E})$ for separated local operators at both signs
  of time without time-reversal symmetry (`Sheet.im_far`).
  [`CylinderZ/BoxCharge.lean`](../CylinderZ/BoxCharge.lean) controls total
  centered box charges via termwise charge conservation (`Sheet.im_total`).
  [`CylinderZ/Decay.lean`](../CylinderZ/Decay.lean),
  [`CylinderZ/Radial.lean`](../CylinderZ/Radial.lean),
  [`CylinderZ/Envelope.lean`](../CylinderZ/Envelope.lean),
  [`CylinderZ/Fence.lean`](../CylinderZ/Fence.lean), and
  [`CylinderZ/Rows.lean`](../CylinderZ/Rows.lean) establish rapid summability
  (`Sheet.corr_rapid`) and zero row sums (`Sheet.row_zero`) for both $W_T$ and
  $L_T$ at every fixed $T > 0$.
* **Uniform moments in $T$.**
  [`CylinderZ/DecayFilter.lean`](../CylinderZ/DecayFilter.lean) bounds
  $\lVert q(f) v_x \rVert$ for cubically decaying multipliers from the plane
  one-site bound (`Energy.spectral_decay`).
  [`CylinderZ/Near.lean`](../CylinderZ/Near.lean) transfers spacetime
  invariance to both kernels (`Sheet.Uniform.ward`, `Sheet.Uniform.lamp`) and
  derives the near-field bound
  $\lvert D_{L_T}(x) \rvert \le 10 (8 \cdot 3^6 C_0)^2 / T^5$
  (`Sheet.Low.lamp_near`).
  [`CylinderZ/Mass.lean`](../CylinderZ/Mass.lean) and
  [`CylinderZ/Moments.lean`](../CylinderZ/Moments.lean) combine the near-field
  box of radius $O(T)$ with the uniform outer exponential tail (`lamp_far`) to
  prove $\sum_x (1 + d_\infty(0, x))^k \lvert D_{L_T}(x) \rvert \le B_k T^{k-3}$
  for all $k \ge 2$ and $T \ge 1$ (`Sheet.Low.moments`).

## 4. Longitudinal Ward identity and uniform Peierls equivalence

* **Longitudinal probes and spectral monotonicity.**
  [`CylinderZ/Ward.lean`](../CylinderZ/Ward.lean) proves the energy-cutoff Ward
  identity $2 \mathrm{Re}\,\langle X \Omega, Y \Omega \rangle - \langle Y \Omega, G_\nu(K) Y \Omega \rangle = \langle X \Omega, W_{1/\nu}(K) X \Omega \rangle$
  (`Energy.ward_form`).
  [`CylinderZ/Overlap.lean`](../CylinderZ/Overlap.lean),
  [`CylinderZ/Harmonic.lean`](../CylinderZ/Harmonic.lean),
  [`CylinderZ/LongWave.lean`](../CylinderZ/LongWave.lean),
  [`CylinderZ/Quadratic.lean`](../CylinderZ/Quadratic.lean),
  [`CylinderZ/Kubo.lean`](../CylinderZ/Kubo.lean), and
  [`CylinderZ/Comparison.lean`](../CylinderZ/Comparison.lean) pass the volume
  limit and then the long-wavelength limit $p \to 0$ (`Sheet.Uniform.longitudinal`)
  and transport pointwise spectral inequalities through both limits
  (`Sheet.Regular.order`, `Sheet.Regular.mono`, `Sheet.Regular.nonneg`).
* **Direct zero-momentum uniform Peierls limit (`uniform_kernel`).**
  [`CylinderZ/Coupling.lean`](../CylinderZ/Coupling.lean),
  [`CylinderZ/Entry.lean`](../CylinderZ/Entry.lean),
  [`CylinderZ/Curvature.lean`](../CylinderZ/Curvature.lean), and
  [`CylinderZ/Center.lean`](../CylinderZ/Center.lean) express
  $Q_\nu(d) - \frac{1}{4}(Q_\nu(d^2 + 1) - Q_\nu(d^2 - 1))$ as a pair sum with
  weight $-\frac{1}{2}(d_y - d_x)^2$ and rewrite interior anchor pairs using
  row/column neutrality into the dipole weights $(d_x - d_z)(d_y - d_w)$ of
  `Sheet.peierls` (`Sheet.center_block`).
  [`CylinderZ/EntryBounds.lean`](../CylinderZ/EntryBounds.lean),
  [`CylinderZ/Dominate.lean`](../CylinderZ/Dominate.lean),
  [`CylinderZ/Majorant.lean`](../CylinderZ/Majorant.lean),
  [`CylinderZ/Flat.lean`](../CylinderZ/Flat.lean),
  [`CylinderZ/Perimeter.lean`](../CylinderZ/Perimeter.lean), and
  [`CylinderZ/Drive.lean`](../CylinderZ/Drive.lean) construct a summable
  translation-invariant majorant for the boundary-pair difference and prove
  per-area perimeter vanishing (`Sheet.Uniform.uniformField`), completing
  `CylinderZ.uniform_kernel`.

## 5. Cylinder-free upper bound and vanishing plane window variance

* **Dyadic upper bound and `BM3` (`upper_from_density`).**
  [`CylinderZ/Weigh.lean`](../CylinderZ/Weigh.lean) proves the pointwise
  spectral inequalities `lamp_dom` ($L_T \le 9^6 W_T$) and `ward_split`
  ($W_T \le 64 L_{T/4} + \frac{1}{3} W_{T/2}$), together with positivity and
  monotonicity of $F_\nu(u)$ (`Sheet.Uniform.positive`, `Sheet.Uniform.anti`,
  `Sheet.Uniform.recur`).
  [`CylinderZ/Upper.lean`](../CylinderZ/Upper.lean) solves the frequency-halving
  recursion (`halve_bound`, `Sheet.Low.upper`) and deduces `BM3` in every
  direction (`Sheet.Low.bm3`), proving `CylinderZ.upper_from_density`.
* **Discrete piecewise-quartic window and fourth-order autocorrelation.**
  [`CylinderZ/Bump.lean`](../CylinderZ/Bump.lean),
  [`CylinderZ/Difference.lean`](../CylinderZ/Difference.lean),
  [`CylinderZ/Line.lean`](../CylinderZ/Line.lean),
  [`CylinderZ/Sequence.lean`](../CylinderZ/Sequence.lean),
  [`CylinderZ/Square.lean`](../CylinderZ/Square.lean), and
  [`CylinderZ/Expand.lean`](../CylinderZ/Expand.lean) construct
  $w(j) = \max(1 - (j / (2 r))^2, 0)^2$ and $f_r(z) = w(z_1) w(z_2)$ with mass
  $r^2 \le V_r \le 25 r^2$, gradient factor $\gamma_r \le 82{,}944$, and
  fourth-order remainder bound $22{,}000{,}000\, r^{-2} \sum_z (1 + d_\infty(0, z))^4 \lvert D(z) \rvert$
  (`Rapid.expand`, `Sheet.Regular.window`).
* **Vanishing plane window fluctuations.**
  [`CylinderZ/Panel.lean`](../CylinderZ/Panel.lean),
  [`CylinderZ/PanelEnergy.lean`](../CylinderZ/PanelEnergy.lean),
  [`CylinderZ/Variance.lean`](../CylinderZ/Variance.lean), and
  [`CylinderZ/Quiet.lean`](../CylinderZ/Quiet.lean) split the filtered window
  norm at energy $\varepsilon / T$ and compare the high-energy remainder with
  $L_{T/M}$, proving uniform vanishing across all centers
  (`Sheet.Low.quiet`) whenever $T (F_{1/T}(e_1) + F_{1/T}(e_2)) \to 0$.

## 6. Plane-to-cylinder transfer on movable squares

* [`CylinderZ/Cut.lean`](../CylinderZ/Cut.lean) bounds the localization error
  of the six-fold filtered square window on both plane and cylinder
  (`Sheet.panel_cut`).
* [`CylinderZ/Contiguity.lean`](../CylinderZ/Contiguity.lean) extracts from
  subsequence contiguity a uniform tail probability threshold
  (`World.Contiguous.threshold`, `World.Contiguous.bridge`).
* [`CylinderZ/Rotation.lean`](../CylinderZ/Rotation.lean) analyzes the bounded
  self-adjoint measurement effect $M_t(X)^* M_t(X)$ where
  $M_t(X) = \frac{1}{2}(e^{\mathrm{i} t X} - 1)$ and proves the one-sided
  second-moment transfer `transfer_test` using the fourth moment solely in the
  receiving cylinder representation.
* [`CylinderZ/Transfer.lean`](../CylinderZ/Transfer.lean) combines
  `Sheet.Low.quiet`, `World.Compressed.fourth_panel`, `Sheet.panel_cut`,
  `World.Contiguous.bridge`, and `transfer_test` to obtain uniform vanishing of
  the filtered cylinder square charges (`Rules.detected_small`).

## 7. Winding averages, two-width obstruction, and interpolation

* **Exact circumferential averaging.**
  [`CylinderZ/Circle.lean`](../CylinderZ/Circle.lean),
  [`CylinderZ/Blend.lean`](../CylinderZ/Blend.lean), and
  [`CylinderZ/Winding.lean`](../CylinderZ/Winding.lean) sum translated square
  windows over $n$ columns and all $L$ circular residues to obtain the exact
  identity `Sheet.Wrap.blend_eq`
  ($A_n = Q_n - \rho L n + E_r - S_n E_r$) and norm bound
  `Sheet.Collar.winding`.
* **Separation-independent boundary correction.**
  [`CylinderZ/Band.lean`](../CylinderZ/Band.lean),
  [`CylinderZ/Column.lean`](../CylinderZ/Column.lean),
  [`CylinderZ/Strip.lean`](../CylinderZ/Strip.lean),
  [`CylinderZ/Accum.lean`](../CylinderZ/Accum.lean),
  [`CylinderZ/ChargeTime.lean`](../CylinderZ/ChargeTime.lean),
  [`CylinderZ/BandTime.lean`](../CylinderZ/BandTime.lean),
  [`CylinderZ/Collar.lean`](../CylinderZ/Collar.lean), and
  [`CylinderZ/Ends.lean`](../CylinderZ/Ends.lean) prove the exact strip-charge
  time derivative $\dot{Q}_n = I_0 - S_n I_0$ (`Sheet.Wrap.strip_start`),
  localize every current and prefix atom within radius $4 r$, and construct a
  single self-adjoint band operator $B$ valid simultaneously at every width $n$
  (`Sheet.Collar.ends`).
* **Exact phase factorization and two-width contradiction (`two_widths`,
  `cofinal_trace`).**
  [`CylinderZ/Neutral.lean`](../CylinderZ/Neutral.lean) proves automatic
  neutrality of every element of the generated band algebra for $2 R < L$
  (`Sheet.Wrap.band_neutral`).
  [`CylinderZ/Offset.lean`](../CylinderZ/Offset.lean),
  [`CylinderZ/Factor.lean`](../CylinderZ/Factor.lean), and
  [`CylinderZ/Twist.lean`](../CylinderZ/Twist.lean) shift the bulk integer
  charge out of the left band into a full band covering the right band to prove
  $e^{2 \pi \mathrm{i} (Q_n + B - S_n B)} = U (S_n U)^*$ without assuming
  $[Q_{b_0}, B] = 0$ (`Sheet.Wrap.factor_ends`, `Sheet.Wrap.twist_action`).
  [`CylinderZ/Phase.lean`](../CylinderZ/Phase.lean) proves the abstract
  two-width inequality `CylinderZ.two_widths`.
  [`CylinderZ/Obstruction.lean`](../CylinderZ/Obstruction.lean),
  [`CylinderZ/BandLimit.lean`](../CylinderZ/BandLimit.lean),
  [`CylinderZ/Scales.lean`](../CylinderZ/Scales.lean), and
  [`CylinderZ/Contradiction.lean`](../CylinderZ/Contradiction.lean) align all
  scale inequalities on a single tail (`World.arrange`), apply `two_widths` at
  $m$ and $m + 1$ (`Sheet.Collar.obstruction`), rule out vanishing trace along
  any cofinal selection (`Rules.no_silent`), and deduce `Rules.on_sizes` and
  `CylinderZ.cofinal_trace`.
* **Circumference-gap interpolation and final assembly (`theorem_Z`).**
  [`CylinderZ/Interpolation.lean`](../CylinderZ/Interpolation.lean) bridges
  consecutive circumferences by first upcrossing (`World.cross`,
  `Rules.all_times`, `Rules.trace_bounds`) and converts between `LinearBounds`
  and `BM4` (`bm4_iff`, `LinearBounds.axes`).
  [`CylinderZ/Optics.lean`](../CylinderZ/Optics.lean) and
  [`Solution.lean`](../Solution.lean) assemble `Rules.optical` and
  `CylinderZ.theorem_Z`.
