import Order.SectorEvolution

/-! Fixed-period regularity of the nonlinear incoming density. This is
used for interchanging mixed operations with the physical integrals. -/
noncomputable section
open LJ Set Filter Topology Real MeasureTheory
open scoped Classical
namespace Orient.Evo.Flow
open Concrete ActionEnergy ActionMeasure Swap.Jet

variable {a : Params} {U : Correction} {r : Run} {p : Period} {j : ℕ} {t : ℝ}
  {C D A : Cloud} {K : ℝ}

lemma energy_estimates (η : 0 < r.a.η) (hi : r.Input j)
    (hp : r.a.radius j ≤ p.L) (lo : r.a.minL j ≤ p.L) (large : 10+r.a.η ≤ p.L)
    (sol : solves r j (r.flow j)) (strong : strongFlow r j p)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ M, Estimates r j p (energy r p (r.flow j t)) M := by
  obtain ⟨C,_,reg,op,_⟩ := gas_energy r.a.w η
  obtain ⟨A,gas⟩ := correction η j (b := C) large reg (by
    rintro n lo' hi' (_|q) hq
    · contradiction
    exact op n lo' hi' q hq)
  suffices ∃ M, Estimates r j p (r.flow j t p) M by
    obtain ⟨M,b⟩ := this
    exact ⟨_,gas.scale_add b (-r.a.β)⟩
  obtain ⟨K,kn,speed⟩ := strong
  obtain ⟨B,base⟩ := (sol.2 p hp).1
  obtain ⟨N,nn,pack⟩ := card_bound p η
  let T := ∑ n ∈ Finset.Icc 1 7,
    |r.a.budget j| * (Fintype.card (Fin n → Fin n) : ℝ)
  let M := max |B| (K+T)
  have m : 0 ≤ M := (abs_nonneg B).trans (le_max_left _ _)
  have bound (X) (hx : r.sectorOK j p X) : |r.flow j t p X| ≤ M :=
    (base t ht X hx).trans ((le_abs_self B).trans (le_max_left ..))
  have old : ∀ n : ℕ, 1 ≤ n → n ≤ 7 →
      opBound r.a.η (r.a.minL j) (r.U j) n (r.a.budget j) false := by
    rintro n l h (_|q) hq
    · contradiction
    exact (hi.1 j le_rfl).2.2 n l h q hq
  have one : 1 ≤ (1+N*2)^7 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  refine ⟨(1+N*2)^7*M,fun X hx => (bound X hx).trans (le_mul_of_one_le_left m one),?_⟩
  intro k x σ hx col
  have data (y) (hy : y ∈ SectorSpace.domain r p k) :
      SectorPartials.Data M y 7 (readSector p σ (r.flow j t p)) := by
    have smooth : ContDiffAt ℝ (↑(7:ℕ)) (readSector p σ (r.flow j t p)) y :=
      (sol.2 p hp).2.1 t ht k y σ hy col
    refine data_of_words smooth fun l len => ?_
    rcases Nat.eq_zero_or_pos l.length with z|pos
    · rw [List.length_eq_zero_iff.mp z]
      exact bound _ (SectorPartials.cloud_valid hy col)
    have initial : |jet l (readSector p σ (r.U j p)) y| ≤ T :=
      word_bound lo old hy σ l pos len
    let F := fun s => mixed (ops l) (sector p (r.flow j s) σ) y Finset.univ
    let G := fun s => mixed (ops l) (sector p (rateField r j s) σ) y Finset.univ
    have rule := speed k y σ hy col (ops l) (by simpa [ops] using len)
    have diff := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F) (f' := G) (C := K) (fun s hs => (rule s hs).1)
      (fun s hs => by rw [Real.norm_eq_abs]; exact (rule s hs).2)
      (left_mem_Icc.mpr zero_le_one) ht
    rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at diff
    have start : |F 0| ≤ T := by
      unfold F
      rw [sol.1,← jet_eq]
      exact initial
    change |jet l (fun z => sector p (r.flow j t) σ z Finset.univ) y| ≤ _
    rw [jet_eq]
    have tri : |F t| ≤ |F t-F 0| + |F 0| := by
      simpa only [sub_add_cancel] using abs_add_le (F t-F 0) (F 0)
    exact tri.trans ((add_le_add
      (diff.trans (mul_le_of_le_one_right (zero_le_one.trans kn) ht.2)) start).trans
        (le_max_right _ _))
  obtain ⟨sm,b⟩ := SectorPartials.to_bound (SectorSpace.domain_open r p k) m data
  refine ⟨sm.contDiffAt ((SectorSpace.domain_open r p k).mem_nhds hx),fun i le =>
    (b x hx i le).trans ?_⟩
  have h := SectorPartials.cloud_valid hx col
  have cnt := pack _ h.1 (fun _ e => (h.2 _ e).1)
  rw [SectorPartials.cloud_card η hx] at cnt
  gcongr

def integrand (r : Run) (j : ℕ) (p : Period) (t : ℝ) (C D : Cloud) (f : Patch)
    (x : ChangeSample r j) :=
  if x.1 ∈ p.domain then
    contribution r j p t (r.flow j t) 1 C D f x.1 (cloud x.2)
  else 0

def exponent (r : Run) (j : ℕ) (p : Period) (t : ℝ) (C D A : Cloud) : Fun :=
  fun v =>
    energy r p (r.flow j t) (Run.move p v C ∪ A) -
      energy r p (r.flow j t) (Run.move p v (C ∪ D))

lemma motion_eq (h : Action.coefficientControl r j p K) (η : 0 < r.a.η)
    (hx : r.sectorOK j p (C ∪ D)) (dis : Disjoint C D) (f : r.labels j C)
    (ht : t ∈ Icc (0:ℝ) 1) {z : Plane} (hz : z ∈ p.domain) (q : Sample (r.a.topBit j+1)) :
    Action.motion r j p (integrand r j p t) C D f.val (z,q) =ᶠ[𝓝 (id : Map)]
      fun v => r.coeff j p z t C D f.val (cloud q) v *
        exp (exponent r j p t C D (cloud q) v) := by
  filter_upwards [sector_near hx η] with v hv
  let f' : r.labels j (Run.move p v C) :=
    ⟨_,label_ready (hv.1.sub Finset.subset_union_left) f⟩
  have nn : 0 ≤ r.coeff j p z t (Run.move p v C) (Run.move p v D) (relabel r j p f.val v)
      (cloud q) id := (h _ _ (Action.moved_sector hv.2) (hv.1.disjoint dis) z hz f' _ t ht).1
  simp only [Action.motion,integrand,ite_eq_left hz,contribution,Pi.one_apply,mul_one,exponent,
    abs_of_nonneg nn,Action.coeff_rebase hv.1 f (cloud q) z t,Function.comp_apply,rebase_self]
  rw [show Run.move p v (C ∪ D) = Run.move p v C ∪ Run.move p v D from Finset.image_union ..]

lemma regular (h : Action.coefficientControl r j p K) (kn : 1 ≤ K)
    (η : 0 < r.a.η) (hc : Central r j p)
    (hx : r.sectorOK j p (C ∪ D)) (dis : Disjoint C D) (f : r.labels j C)
    (ht : t ∈ Icc (0:ℝ) 1) {M : ℝ} (b : Estimates r j p (energy r p (r.flow j t)) M)
    (x : ChangeSample r j) :
    Action.RegularAt (C ∪ D) 7 (Action.motion r j p (integrand r j p t) C D f.val x)
      (2^7*(2^7*(K*1*expCost M)*expCost M)) := by
  obtain ⟨z,q⟩ := x
  have hn : 0 ≤ expCost M := b.exp.nonneg
  by_cases hz : z ∈ p.domain
  case neg =>
    have zero : Action.RegularAt (C ∪ D) 7 (fun _ => 0) 0 :=
      ⟨zero_bound ..,Action.constant_words _ _ _⟩
    exact (zero.weaken (by positivity)).congr (.of_forall fun _ => by simp [Action.motion,integrand,hz])
  obtain ⟨_,_,words⟩ := sector_partials (p := p) (j := j) η
  have a := Action.target_product h η hc hx dis hz f (sample_colours q) ht ht false
    ((words _ _).2 (b.exp.mask le_rfl))
  have c := Action.source_product η ((words _ _).2 (b.neg.exp.mask le_rfl)) hx a rfl
  refine c.congr (EventuallyEq.trans ?_ (motion_eq h η hx dis f ht hz q).symm)
  filter_upwards [sector_near hx η] with v hv
  let Y := Run.move p v C ∪ cloud q
  let H := energy r p (r.flow j t)
  let g := r.coeff j p z t C D f.val (cloud q)
  change g v * Dyn.masked r j p (fun X => exp (H X)) Y *
    Dyn.masked r j p (fun X => exp (-H X)) (Run.move p v (C ∪ D)) =
    g v * exp (H Y - H (Run.move p v (C ∪ D)))
  by_cases off : g v = 0
  · rw [off,zero_mul,zero_mul,zero_mul]
  have ok := (Action.active_target hc hv.1 hv.2 dis f (sample_colours q) off).1
  rw [Dyn.masked,Dyn.masked,ite_eq_left ok,ite_eq_left hv.2,sub_eq_add_neg,exp_add,mul_assoc]

theorem flow_density (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
    ∀ j, (run a U).Input j → ∀ p : Period, a.radius j ≤ p.L → ∀ t ∈ Icc (0:ℝ) 1,
    let r := run a U
    coefficientBounds r j p ∧ ∃ K : ℝ, 0 ≤ K ∧
      Action.Average.Terms r j p (integrand r j p t) K := by
  filter_upwards [sector_evolution w,coefficient_bounds w,Vib.free_uniform w,four_integrals w,
    Low.fine_event w,Swap.local_scale w] with a flow bound free four fine sc
  intro n v c U hu j hi p hp t ht r
  obtain ⟨sol,strong⟩ := flow n v c U hu j hi
  have coef := bound n v c U hu j hi (free n v c U hu j hi).2 (gates v hu j)
    (four n v c U hu j hi) p hp
  obtain ⟨one,_,_,far,low⟩ := Swap.period_bounds n sc hp
  have large : 10 + a.η ≤ p.L := by
    linarith only [far,one,sc.2.1,mul_le_mul_of_nonneg_right (Swap.K_large a)
      (Nat.cast_nonneg (a.R j) : 0 ≤ (a.R j:ℝ))]
  obtain ⟨M,b⟩ := energy_estimates v.2.2.1 hi hp low large sol (strong p hp) ht
  have d : ActionMeasure.Data a U j p :=
    ⟨v,hi,Nat.cast_pos.mp (zero_lt_one.trans_le one),fine.1,low⟩
  have mv := sector_borel (j := j) (p := p) (r := r) (w := r.flow j t p) v.2.2.1
    (fun k x σ sep col => ((sol.2 p hp).2.1 t ht k x σ sep col).continuousAt)
  refine ⟨coef,?_⟩
  obtain ⟨K,kn,h⟩ := coef
  have hn : 0 ≤ expCost M := b.exp.nonneg
  refine ⟨2^7*(2^7*(K*1*expCost M)*expCost M),by positivity,?_⟩
  intro C D hx dis f
  refine ⟨?_,regular h kn v.2.2.1 (central a U j p) hx dis f ht b⟩
  have mw : Dyn.RealBorel (Dyn.masked r j p (1 : Cloud → ℝ)) :=
    Dyn.masked_meas fun _ _ _ _ => measurable_const
  exact Measurable.ite (measurable_fst p.domain_measurable)
    (d.contribution_meas hx dis f mv mw t) measurable_const

end Orient.Evo.Flow
