import LJLocal.Torus
import LJLocal.OrderPer
import LJLocal.Volume
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# The volume lemma on the torus
-/

open MeasureTheory Filter Topology
open scoped Real ENNReal

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat firstShell)

/-! ### Coordinates of `a A₂` -/

noncomputable def co1 (z : Plane) : ℝ := z 0 / aLJ - z 1 / (aLJ * Real.sqrt 3)
noncomputable def co2 (z : Plane) : ℝ := 2 * z 1 / (aLJ * Real.sqrt 3)

lemma co1_ev (p : ℤ × ℤ) : co1 (ev p) = p.1 := by
  have := aLJ_pos.ne'
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  simp only [co1, ev_apply0, ev_apply1]
  field_simp; ring

lemma co2_ev (p : ℤ × ℤ) : co2 (ev p) = p.2 := by
  have := aLJ_pos.ne'
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  simp only [co2, ev_apply1]
  field_simp

lemma co1_add (u v : Plane) : co1 (u + v) = co1 u + co1 v := by
  simp only [co1, PiLp.add_apply]; ring
lemma co2_add (u v : Plane) : co2 (u + v) = co2 u + co2 v := by
  simp only [co2, PiLp.add_apply]; ring
lemma co1_sub (u v : Plane) : co1 (u - v) = co1 u - co1 v := by
  simp only [co1, PiLp.sub_apply]; ring
lemma co2_sub (u v : Plane) : co2 (u - v) = co2 u - co2 v := by
  simp only [co2, PiLp.sub_apply]; ring

lemma norm_sq_co (z : Plane) :
    ‖z‖ ^ 2 = aLJ ^ 2 * (co1 z ^ 2 + co1 z * co2 z + co2 z ^ 2) := by
  have ha := aLJ_pos.ne'
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : Real.sqrt 3 ≠ 0 := by positivity
  rw [norm_sq_coord]
  unfold co1 co2
  field_simp
  linear_combination (z 1 ^ 2) * h3

lemma measurable_co1 : Measurable co1 := by
  have c0 : Measurable fun v : Plane => v 0 := (PiLp.continuous_apply 2 _ 0).measurable
  have c1 : Measurable fun v : Plane => v 1 := (PiLp.continuous_apply 2 _ 1).measurable
  exact (c0.div_const _).sub (c1.div_const _)

lemma measurable_co2 : Measurable co2 := by
  have c1 : Measurable fun v : Plane => v 1 := (PiLp.continuous_apply 2 _ 1).measurable
  exact (c1.const_mul _).div_const _

/-- Index of the rhombus of side `a/2` containing `z`. -/
noncomputable def rc (z : Plane) : ℤ × ℤ := (⌊2 * co1 z⌋, ⌊2 * co2 z⌋)

lemma measurable_rc : Measurable rc :=
  (Int.measurable_floor.comp (measurable_co1.const_mul 2)).prodMk
    (Int.measurable_floor.comp (measurable_co2.const_mul 2))

lemma rc_add_ev (z : Plane) (n : ℤ × ℤ) : rc (z + ev n) = rc z + (2 : ℤ) • n := by
  have e : ∀ (t : ℝ) (m : ℤ), ⌊2 * (t + m)⌋ = ⌊2 * t⌋ + 2 * m := by
    intro t m
    rw [mul_add, show (2:ℝ) * (m:ℝ) = ((2 * m : ℤ) : ℝ) by push_cast; ring, Int.floor_add_intCast]
  unfold rc
  rw [co1_add, co2_add, co1_ev, co2_ev, e, e]
  ext <;> simp

lemma norm_sq_lt_of_rc {u v : Plane} (h : rc u = rc v) : ‖u - v‖ ^ 2 < 3 / 4 * aLJ ^ 2 := by
  have ha := aLJ_pos
  have key : ∀ s t : ℝ, ⌊2 * s⌋ = ⌊2 * t⌋ → -(1 / 2) < s - t ∧ s - t < 1 / 2 := by
    intro s t e
    have h1 := abs_lt.mp (Int.abs_sub_lt_one_of_floor_eq_floor e)
    constructor <;> linarith [h1.1, h1.2]
  rw [rc, rc, Prod.mk.injEq] at h
  obtain ⟨a1, a2⟩ := key _ _ h.1
  obtain ⟨b1, b2⟩ := key _ _ h.2
  rw [norm_sq_co, co1_sub, co2_sub, mul_comm (3 / 4 : ℝ)]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  set p := co1 u - co1 v
  set q := co2 u - co2 v
  have s1 : p ^ 2 < 1 / 4 := by nlinarith
  have s2 : q ^ 2 < 1 / 4 := by nlinarith
  nlinarith [sq_nonneg (p - q)]

lemma rc_near {u v : Plane} (h : ‖u - v‖ ≤ 13 / 10 * aLJ) :
    |(rc u).1 - (rc v).1| ≤ 4 ∧ |(rc u).2 - (rc v).2| ≤ 4 := by
  have ha := aLJ_pos
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sq_co, co1_sub, co2_sub, mul_pow, mul_comm ((13 / 10 : ℝ) ^ 2)] at h1
  have h2 := le_of_mul_le_mul_left h1 (by positivity : 0 < aLJ ^ 2)
  set p := co1 u - co1 v with hp
  set q := co2 u - co2 v with hq
  have key : ∀ s t : ℝ, (s - t) ^ 2 ≤ 64 / 25 →
      |⌊2 * s⌋ - ⌊2 * t⌋| ≤ 4 := by
    intro s t hst
    have h3 : |s - t| ≤ 8 / 5 := by
      refine (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) two_ne_zero).mp ?_
      rw [sq_abs]; refine hst.trans (by norm_num)
    have h4 := abs_le.mp h3
    have h5 := Int.floor_le (2 * s)
    have h6 := Int.lt_floor_add_one (2 * s)
    have h7 := Int.floor_le (2 * t)
    have h8 := Int.lt_floor_add_one (2 * t)
    have h9 : ((⌊2 * s⌋ - ⌊2 * t⌋ : ℤ) : ℝ) < 5 := by push_cast; linarith [h4.2]
    have h10 : (-5 : ℝ) < ((⌊2 * s⌋ - ⌊2 * t⌋ : ℤ) : ℝ) := by push_cast; linarith [h4.1]
    have h11 : ⌊2 * s⌋ - ⌊2 * t⌋ < 5 := by exact_mod_cast h9
    have h12 : -5 < ⌊2 * s⌋ - ⌊2 * t⌋ := by exact_mod_cast h10
    rw [abs_le]; omega
  have s1 : p ^ 2 ≤ 64 / 25 := by
    have : 3 / 4 * p ^ 2 ≤ p ^ 2 + p * q + q ^ 2 := by nlinarith [sq_nonneg (p / 2 + q)]
    norm_num at h2 ⊢; linarith
  have s2 : q ^ 2 ≤ 64 / 25 := by
    have : 3 / 4 * q ^ 2 ≤ p ^ 2 + p * q + q ^ 2 := by nlinarith [sq_nonneg (q / 2 + p)]
    norm_num at h2 ⊢; linarith
  exact ⟨key _ _ s1, key _ _ s2⟩

lemma volume_rc (k : ℤ × ℤ) : volume (rc ⁻¹' {k}) ≤ ENNReal.ofReal (π * aLJ ^ 2) := by
  have ha := aLJ_pos
  rcases (rc ⁻¹' {k}).eq_empty_or_nonempty with h | ⟨w, hw⟩
  · rw [h, measure_empty]; exact zero_le
  have hsub : rc ⁻¹' {k} ⊆ Metric.closedBall w aLJ := by
    intro z hz
    have h1 := norm_sq_lt_of_rc (u := z) (v := w) (hz.trans hw.symm)
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) ha.le two_ne_zero).mp ?_
    nlinarith
  refine (measure_mono hsub).trans (le_of_eq ?_)
  rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow ha.le,
    ENNReal.ofReal_mul Real.pi_pos.le, mul_comm]

/-! ### Representatives and fundamental domains -/

lemma perShift_injective {b1 b2 : ℤ × ℤ} (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) :
    Function.Injective (perShift b1 b2) := by
  intro s t h
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [perShift, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at e1 e2
  have f1 : (b1.1 * b2.2 - b1.2 * b2.1) * (s.1 - t.1) = 0 := by
    linear_combination b2.2 * e1 - b2.1 * e2
  have f2 : (b1.1 * b2.2 - b1.2 * b2.1) * (s.2 - t.2) = 0 := by
    linear_combination b1.1 * e2 - b1.2 * e1
  have g1 := (mul_eq_zero.mp f1).resolve_left hdet
  have g2 := (mul_eq_zero.mp f2).resolve_left hdet
  exact Prod.ext (by omega) (by omega)

/-- A complete system of representatives modulo the period lattice. -/
lemma exists_reps {b1 b2 : ℤ × ℤ} {N : ℕ} (hN : 0 < N)
    (hdet : (b1.1 * b2.2 - b1.2 * b2.1).natAbs = N) :
    ∃ reps : Fin N → ℤ × ℤ,
      Function.Bijective fun q : Fin N × (ℤ × ℤ) => reps q.1 + perShift b1 b2 q.2 := by
  classical
  have hd0 : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0 := by
    intro h; rw [h] at hdet; simp at hdet; omega
  let f : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
    { toFun := perShift b1 b2
      map_add' := fun s t => by
        unfold perShift; rw [Prod.fst_add, Prod.snd_add, add_smul, add_smul]; abel
      map_smul' := fun c s => by
        unfold perShift
        rw [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul, smul_smul]
        rfl }
  have hf : Function.Injective f := perShift_injective hd0
  set L : Submodule ℤ (ℤ × ℤ) := LinearMap.range f with hL
  set bs : Module.Basis (Fin 2) ℤ (ℤ × ℤ) := Module.Basis.finTwoProd ℤ with hbs
  set bL : Module.Basis (Fin 2) ℤ L := bs.map (LinearEquiv.ofInjective f hf) with hbL
  have hcard := Submodule.natAbs_det_basis_change bs L bL
  have hdetv : bs.det (Subtype.val ∘ bL) = b1.1 * b2.2 - b1.2 * b2.1 := by
    have e : (Subtype.val ∘ bL : Fin 2 → ℤ × ℤ) = f ∘ bs := by
      funext i
      change ((bL i : L) : ℤ × ℤ) = f (bs i)
      rw [hbL, Module.Basis.map_apply]; rfl
    rw [e, Module.Basis.det_apply, Matrix.det_fin_two]
    have h0 : f (bs 0) = b1 := by
      change perShift b1 b2 (bs 0) = b1
      simp [hbs, perShift, Module.Basis.finTwoProd_zero]
    have h1 : f (bs 1) = b2 := by
      change perShift b1 b2 (bs 1) = b2
      simp [hbs, perShift, Module.Basis.finTwoProd_one]
    simp only [Module.Basis.toMatrix_apply, Function.comp_apply, h0, h1]
    simp [hbs, Module.Basis.finTwoProd]
    ring
  rw [hdetv, hdet] at hcard
  have hfin : Finite ((ℤ × ℤ) ⧸ L) := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype ((ℤ × ℤ) ⧸ L) := Fintype.ofFinite _
  have hc : Fintype.card ((ℤ × ℤ) ⧸ L) = N := by
    rw [← Nat.card_eq_fintype_card, ← hcard]
  set e : Fin N ≃ (ℤ × ℤ) ⧸ L := (Fintype.equivFinOfCardEq hc).symm with he
  set reps : Fin N → ℤ × ℤ := fun i => Quotient.out (e i) with hreps
  have hmk : ∀ i, (Submodule.Quotient.mk (reps i) : (ℤ × ℤ) ⧸ L) = e i := fun i =>
    Quotient.out_eq (e i)
  have hL0 : ∀ s, (Submodule.Quotient.mk (perShift b1 b2 s) : (ℤ × ℤ) ⧸ L) = 0 := fun s =>
    (Submodule.Quotient.mk_eq_zero L).mpr ⟨s, rfl⟩
  refine ⟨reps, fun p q h => ?_, fun n => ?_⟩
  · have h1 := congrArg (Submodule.Quotient.mk (p := L)) h
    rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_add, hL0, hL0, add_zero, add_zero,
      hmk, hmk] at h1
    have h2 : p.1 = q.1 := e.injective h1
    have h3 := h
    simp only [h2] at h3
    exact Prod.ext h2 (perShift_injective hd0 (add_left_cancel h3))
  · set i := e.symm (Submodule.Quotient.mk n) with hi
    have h1 : (Submodule.Quotient.mk (n - reps i) : (ℤ × ℤ) ⧸ L) = 0 := by
      rw [Submodule.Quotient.mk_sub, hmk, hi, e.apply_symm_apply, sub_self]
    obtain ⟨s, hs⟩ := (Submodule.Quotient.mk_eq_zero L).mp h1
    refine ⟨(i, s), ?_⟩
    change reps i + perShift b1 b2 s = n
    rw [show perShift b1 b2 s = n - reps i from hs]; abel

/-- The centred unit rhombus. -/
def rhomb : Set Plane := {z | co1 z ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2) ∧
  co2 z ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2)}

/-- A fundamental domain made of unit rhombi around representatives. -/
def repDom {N : ℕ} (reps : Fin N → ℤ × ℤ) : Set Plane := {z | ∃ i, z - ev (reps i) ∈ rhomb}

lemma measurableSet_rhomb : MeasurableSet rhomb :=
  (measurable_co1 measurableSet_Ico).inter (measurable_co2 measurableSet_Ico)

lemma measurableSet_repDom {N : ℕ} (reps : Fin N → ℤ × ℤ) : MeasurableSet (repDom reps) := by
  have e : repDom reps = ⋃ i, (fun z => z - ev (reps i)) ⁻¹' rhomb := by
    ext z; simp [repDom]
  rw [e]
  exact MeasurableSet.iUnion fun i => measurableSet_rhomb.preimage (measurable_id.sub_const _)

lemma mem_rhomb_sub (z : Plane) (m : ℤ × ℤ) :
    z - ev m ∈ rhomb ↔ m = (⌊co1 z + 1 / 2⌋, ⌊co2 z + 1 / 2⌋) := by
  have key : ∀ (t : ℝ) (k : ℤ), t - k ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2) ↔ k = ⌊t + 1 / 2⌋ := by
    intro t k
    rw [eq_comm, Int.floor_eq_iff, Set.mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  unfold rhomb
  rw [Set.mem_setOf_eq, co1_sub, co2_sub, co1_ev, co2_ev, key, key, Prod.ext_iff]

lemma repDom_unique {b1 b2 : ℤ × ℤ} {N : ℕ} {reps : Fin N → ℤ × ℤ}
    (hbij : Function.Bijective fun q : Fin N × (ℤ × ℤ) => reps q.1 + perShift b1 b2 q.2)
    (z : Plane) : ∃! s : ℤ × ℤ, z - lv b1 b2 s ∈ repDom reps := by
  set n : ℤ × ℤ := (⌊co1 z + 1 / 2⌋, ⌊co2 z + 1 / 2⌋) with hn
  have key : ∀ (s : ℤ × ℤ) (i : Fin N), z - lv b1 b2 s - ev (reps i) ∈ rhomb ↔
      reps i + perShift b1 b2 s = n := by
    intro s i
    have e : z - lv b1 b2 s - ev (reps i) = z - ev (reps i + perShift b1 b2 s) := by
      rw [ev_add, lv]; abel
    rw [e, mem_rhomb_sub]
  obtain ⟨⟨i, s⟩, h⟩ := hbij.2 n
  refine ⟨s, ⟨i, (key s i).mpr h⟩, fun t ⟨j, hj⟩ => ?_⟩
  have h1 := (key t j).mp hj
  have := hbij.1 (a₁ := (j, t)) (a₂ := (i, s)) (h1.trans h.symm)
  exact (Prod.mk.inj this).2

/-- The inverse coordinates of the period lattice. -/
lemma perCell_unique {b1 b2 : ℤ × ℤ} (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) :
    (MeasurableSet (perCell b1 b2)) ∧
      ∀ z : Plane, ∃! s : ℤ × ℤ, z - lv b1 b2 s ∈ perCell b1 b2 := by
  set d : ℝ := (b1.1 : ℝ) * b2.2 - b1.2 * b2.1 with hd
  have hd0 : d ≠ 0 := by rw [hd]; exact_mod_cast hdet
  set al : Plane → ℝ := fun z => (co1 z * b2.2 - co2 z * b2.1) / d with hal
  set be : Plane → ℝ := fun z => (b1.1 * co2 z - b1.2 * co1 z) / d with hbe
  have hco : ∀ (s t : ℝ), co1 (s • ev b1 + t • ev b2) = s * b1.1 + t * b2.1 ∧
      co2 (s • ev b1 + t • ev b2) = s * b1.2 + t * b2.2 := by
    intro s t
    have e1 := co1_ev b1
    have e2 := co1_ev b2
    have f1 := co2_ev b1
    have f2 := co2_ev b2
    have l1 : ∀ (r : ℝ) (w : Plane), co1 (r • w) = r * co1 w := by
      intro r w; simp only [co1, PiLp.smul_apply, smul_eq_mul]; ring
    have l2 : ∀ (r : ℝ) (w : Plane), co2 (r • w) = r * co2 w := by
      intro r w; simp only [co2, PiLp.smul_apply, smul_eq_mul]; ring
    rw [co1_add, co2_add, l1, l1, l2, l2, e1, e2, f1, f2]
    exact ⟨rfl, rfl⟩
  have hrec : ∀ z : Plane, z = al z • ev b1 + be z • ev b2 := by
    intro z
    have h1 : co1 (z - (al z • ev b1 + be z • ev b2)) = 0 := by
      rw [co1_sub, (hco _ _).1]
      simp only [hal, hbe]; field_simp; rw [hd]; ring
    have h2 : co2 (z - (al z • ev b1 + be z • ev b2)) = 0 := by
      rw [co2_sub, (hco _ _).2]
      simp only [hal, hbe]; field_simp; rw [hd]; ring
    have h3 := norm_sq_co (z - (al z • ev b1 + be z • ev b2))
    rw [h1, h2] at h3
    have h4 : ‖z - (al z • ev b1 + be z • ev b2)‖ = 0 := by
      have : ‖z - (al z • ev b1 + be z • ev b2)‖ ^ 2 = 0 := by rw [h3]; ring
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    exact sub_eq_zero.mp (norm_eq_zero.mp h4)
  have huniq : ∀ s t : ℝ, al (s • ev b1 + t • ev b2) = s ∧ be (s • ev b1 + t • ev b2) = t := by
    intro s t
    simp only [hal, hbe, (hco s t).1, (hco s t).2]
    constructor <;> (field_simp; rw [hd]; ring)
  have hmem : ∀ z, z ∈ perCell b1 b2 ↔ al z ∈ Set.Ico (0 : ℝ) 1 ∧ be z ∈ Set.Ico (0 : ℝ) 1 := by
    intro z
    constructor
    · rintro ⟨s, t, hs, ht, e⟩
      change z = s • ev b1 + t • ev b2 at e
      rw [e, (huniq s t).1, (huniq s t).2]
      exact ⟨hs, ht⟩
    · rintro ⟨hs, ht⟩
      exact ⟨al z, be z, hs, ht, hrec z⟩
  have hsub : ∀ (z : Plane) (s : ℤ × ℤ), al (z - lv b1 b2 s) = al z - s.1 ∧
      be (z - lv b1 b2 s) = be z - s.2 := by
    intro z s
    have hl : lv b1 b2 s = (s.1 : ℝ) • ev b1 + (s.2 : ℝ) • ev b2 := by
      rw [lv, perShift, ev_lin]
    have e : z - lv b1 b2 s = (al z - s.1) • ev b1 + (be z - s.2) • ev b2 := by
      conv_lhs => rw [hrec z, hl]
      rw [sub_smul, sub_smul]; abel
    rw [e]
    exact ⟨(huniq _ _).1, (huniq _ _).2⟩
  refine ⟨?_, fun z => ?_⟩
  · have e : perCell b1 b2 = al ⁻¹' Set.Ico 0 1 ∩ be ⁻¹' Set.Ico 0 1 := by
      ext z; exact hmem z
    have m1 : Measurable al :=
      ((measurable_co1.mul_const _).sub (measurable_co2.mul_const _)).div_const _
    have m2 : Measurable be :=
      ((measurable_co2.const_mul _).sub (measurable_co1.const_mul _)).div_const _
    rw [e]
    exact (m1 measurableSet_Ico).inter (m2 measurableSet_Ico)
  have key : ∀ (t : ℝ) (k : ℤ), t - k ∈ Set.Ico (0 : ℝ) 1 ↔ k = ⌊t⌋ := by
    intro t k
    rw [eq_comm, Int.floor_eq_iff, Set.mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hiff : ∀ s : ℤ × ℤ, z - lv b1 b2 s ∈ perCell b1 b2 ↔ s = (⌊al z⌋, ⌊be z⌋) := by
    intro s
    rw [hmem, (hsub z s).1, (hsub z s).2, key, key, Prod.ext_iff]
  exact ⟨_, (hiff _).mpr rfl, fun s hs => (hiff s).mp hs⟩

/-- Integrals of periodic functions do not depend on the fundamental domain. -/
lemma lintegral_domain {N : ℕ} {b1 b2 : ℤ × ℤ} (F F' : Set Plane) (hF : MeasurableSet F)
    (hF' : MeasurableSet F') (h1 : ∀ z, ∃! s, z - lv b1 b2 s ∈ F)
    (h2 : ∀ z, ∃! s, z - lv b1 b2 s ∈ F') (f : (Fin N → Plane) → ℝ≥0∞) (hf : Measurable f)
    (hper : ∀ (x : Fin N → Plane) (g : Fin N → ℤ × ℤ), f (x + fun i => lv b1 b2 (g i)) = f x) :
    ∫⁻ x in Set.univ.pi (fun _ : Fin N => F), f x =
      ∫⁻ x in Set.univ.pi (fun _ : Fin N => F'), f x := by
  classical
  set S : Set (Fin N → Plane) := Set.univ.pi fun _ => F with hS
  set S' : Set (Fin N → Plane) := Set.univ.pi fun _ => F' with hS'
  have mS : MeasurableSet S := MeasurableSet.univ_pi fun _ => hF
  have mS' : MeasurableSet S' := MeasurableSet.univ_pi fun _ => hF'
  set ℓ : (Fin N → ℤ × ℤ) → Fin N → Plane := fun g i => lv b1 b2 (g i) with hℓ
  have uniq : ∀ (E : Set Plane), (∀ z, ∃! s, z - lv b1 b2 s ∈ E) → ∀ (x : Fin N → Plane),
      ∃! g : Fin N → ℤ × ℤ, x - ℓ g ∈ Set.univ.pi fun _ : Fin N => E := by
    intro E h x
    choose g hg hu using fun i => h (x i)
    refine ⟨g, fun i _ => hg i, fun g' hg' => funext fun i => hu i _ ?_⟩
    exact hg' i (Set.mem_univ _)
  have one : ∀ (E : Set Plane), (∀ z, ∃! s, z - lv b1 b2 s ∈ E) → ∀ (x : Fin N → Plane),
      ∑' g : Fin N → ℤ × ℤ, (Set.univ.pi fun _ : Fin N => E).indicator (1 : (Fin N → Plane) → ℝ≥0∞)
        (x - ℓ g) = 1 := by
    intro E h x
    obtain ⟨g, hg, hu⟩ := uniq E h x
    rw [tsum_eq_single g]
    · rw [Set.indicator_of_mem hg]; rfl
    · intro g' hg'
      exact Set.indicator_of_notMem (fun c => hg' (hu g' c)) _
  have m1 : ∀ g : Fin N → ℤ × ℤ, Measurable fun x : Fin N → Plane =>
      S.indicator f x * S'.indicator 1 (x - ℓ g) := fun g =>
    (hf.indicator mS).mul ((measurable_one.indicator mS').comp (measurable_id.sub_const _))
  have m2 : ∀ g : Fin N → ℤ × ℤ, Measurable fun x : Fin N → Plane =>
      S'.indicator f x * S.indicator 1 (x - ℓ g) := fun g =>
    (hf.indicator mS').mul ((measurable_one.indicator mS).comp (measurable_id.sub_const _))
  have e1 : ∫⁻ x in S, f x = ∑' g, ∫⁻ x, S.indicator f x * S'.indicator 1 (x - ℓ g) := by
    rw [← lintegral_tsum (fun g => (m1 g).aemeasurable), ← lintegral_indicator mS]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.tsum_mul_left, hS', one F' h2, mul_one]
  have e2 : ∫⁻ x in S', f x = ∑' g, ∫⁻ x, S'.indicator f x * S.indicator 1 (x - ℓ g) := by
    rw [← lintegral_tsum (fun g => (m2 g).aemeasurable), ← lintegral_indicator mS']
    refine lintegral_congr fun x => ?_
    rw [ENNReal.tsum_mul_left, hS, one F h1, mul_one]
  rw [e1, e2, ← (Equiv.neg (Fin N → ℤ × ℤ)).tsum_eq
    (fun g => ∫⁻ x, S'.indicator f x * S.indicator 1 (x - ℓ g))]
  refine tsum_congr fun g => ?_
  rw [← lintegral_add_right_eq_self
    (fun x => S.indicator f x * S'.indicator 1 (x - ℓ g)) (ℓ g)]
  refine lintegral_congr fun x => ?_
  have hn : ℓ ((Equiv.neg (Fin N → ℤ × ℤ)) g) = -ℓ g := by
    funext i; simp [hℓ, lv_neg]
  rw [hn, sub_neg_eq_add, add_sub_cancel_right]
  have hfx : f (x + ℓ g) = f x := hper x g
  simp only [Set.indicator_apply, Pi.one_apply, hfx]
  split <;> split <;> simp

/-! ### The energy per period -/

variable {N : ℕ} {b1 b2 : ℤ × ℤ}

lemma measurable_perEnergy (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) :
    Measurable fun x : Fin N → Plane => perEnergy b1 b2 x := by
  unfold perEnergy
  refine (Finset.measurable_sum _ fun i _ => ?_).const_mul _
  have hm : ∀ q : Fin N × (ℤ × ℤ), Measurable fun x : Fin N → Plane =>
      V ‖x i - lifted b1 b2 x q‖ := by
    intro q
    refine measurable_V.comp (Measurable.norm ?_)
    exact (measurable_pi_apply i).sub ((measurable_pi_apply q.1).add_const _)
  refine measurable_of_tendsto_metrizable' atTop
    (f := fun (S : Finset (Fin N × (ℤ × ℤ))) (x : Fin N → Plane) =>
      ∑ q ∈ S, V ‖x i - lifted b1 b2 x q‖)
    (fun S => Finset.measurable_sum _ fun q _ => hm q) ?_
  rw [tendsto_pi_nhds]
  intro x
  exact (summable_per hdet x (x i)).hasSum

lemma measurable_perExcess (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) :
    Measurable fun x : Fin N → Plane => perExcess b1 b2 x :=
  (measurable_perEnergy hdet).sub_const _

/-- Relabelling of the images under a period shift of each particle. -/
def shiftE (g : Fin N → ℤ × ℤ) : Fin N × (ℤ × ℤ) ≃ Fin N × (ℤ × ℤ) where
  toFun q := (q.1, q.2 + g q.1)
  invFun q := (q.1, q.2 - g q.1)
  left_inv q := by simp
  right_inv q := by simp

lemma lifted_shiftE (x : Fin N → Plane) (g : Fin N → ℤ × ℤ) (q : Fin N × (ℤ × ℤ)) :
    lifted b1 b2 (x + fun i => lv b1 b2 (g i)) q = lifted b1 b2 x (shiftE g q) := by
  change x q.1 + lv b1 b2 (g q.1) + lv b1 b2 q.2 = x q.1 + lv b1 b2 (q.2 + g q.1)
  rw [lv_add]; abel

lemma perEnergy_shift (x : Fin N → Plane) (g : Fin N → ℤ × ℤ) :
    perEnergy b1 b2 (x + fun i => lv b1 b2 (g i)) = perEnergy b1 b2 x := by
  unfold perEnergy
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ q : Fin N × (ℤ × ℤ),
      V ‖(x + fun i => lv b1 b2 (g i)) i - lifted b1 b2 (x + fun i => lv b1 b2 (g i)) q‖ =
      V ‖x i - lifted b1 b2 x (q.1, q.2 + g q.1 - g i)‖ := by
    intro q
    congr 2
    change x i + lv b1 b2 (g i) - (x q.1 + lv b1 b2 (g q.1) + lv b1 b2 q.2) =
      x i - (x q.1 + lv b1 b2 (q.2 + g q.1 - g i))
    rw [lv_sub, lv_add]; abel
  rw [tsum_congr h]
  let e : Fin N × (ℤ × ℤ) ≃ Fin N × (ℤ × ℤ) :=
    { toFun := fun q => (q.1, q.2 + g q.1 - g i)
      invFun := fun q => (q.1, q.2 - g q.1 + g i)
      left_inv := fun q => by
        refine Prod.ext rfl ?_
        change q.2 + g q.1 - g i - g q.1 + g i = q.2
        abel
      right_inv := fun q => by
        refine Prod.ext rfl ?_
        change q.2 - g q.1 + g i + g q.1 - g i = q.2
        abel }
  exact e.tsum_eq (fun q => V ‖x i - lifted b1 b2 x q‖)

lemma perEnergy_perm (x : Fin N → Plane) (σ : Equiv.Perm (Fin N)) :
    perEnergy b1 b2 (fun i => x (σ i)) = perEnergy b1 b2 x := by
  unfold perEnergy
  congr 1
  rw [← Equiv.sum_comp σ (fun i => ∑' q : Fin N × (ℤ × ℤ), V ‖x i - lifted b1 b2 x q‖)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (σ.prodCongr (Equiv.refl (ℤ × ℤ))).tsum_eq
    (fun q => V ‖x (σ i) - lifted b1 b2 x q‖)

lemma lifted_injective_iff (x : Fin N → Plane) :
    Function.Injective (lifted b1 b2 x) ↔
      ∀ i j s, x i = lifted b1 b2 x (j, s) → j = i ∧ s = 0 := by
  constructor
  · intro h i j s e
    have := h (a₁ := (i, 0)) (a₂ := (j, s)) (by rw [lifted_zero]; exact e)
    rw [Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2.symm⟩
  · intro h p q e
    have h1 : x p.1 = lifted b1 b2 x (q.1, q.2 - p.2) := by
      have e' : x p.1 + lv b1 b2 p.2 = x q.1 + lv b1 b2 q.2 := e
      rw [lifted_eq]
      change x p.1 = x q.1 + lv b1 b2 (q.2 - p.2)
      rw [lv_sub, ← add_sub_assoc, ← e', add_sub_cancel_right]
    obtain ⟨a, b⟩ := h _ _ _ h1
    exact Prod.ext a.symm (sub_eq_zero.mp b).symm

/-- Configurations with congruent particles form a null set. -/
lemma volume_not_incongruent (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) :
    volume {x : Fin N → Plane | ¬ Function.Injective (lifted b1 b2 x)} = 0 := by
  have h : {x : Fin N → Plane | ¬ Function.Injective (lifted b1 b2 x)} ⊆
      ⋃ q : {q : Fin N × Fin N × (ℤ × ℤ) // q.1 ≠ q.2.1},
        {x | x q.1.1 = x q.1.2.1 + lv b1 b2 q.1.2.2} := by
    intro x hx
    rw [Set.mem_setOf_eq, lifted_injective_iff] at hx
    push Not at hx
    obtain ⟨i, j, s, e, hne⟩ := hx
    have hij : i ≠ j := by
      intro hij
      subst hij
      have h1 : lv b1 b2 s = 0 := by
        have e' : x i = x i + lv b1 b2 s := e
        exact left_eq_add.mp e'
      have h2 : perShift b1 b2 s = 0 := by
        have h3 : ‖ev (perShift b1 b2 s)‖ = 0 := by rw [← lv, h1, norm_zero]
        by_contra hc
        exact absurd (aLJ_le_norm_ev hc) (by rw [h3]; exact not_le.mpr aLJ_pos)
      have h4 : s = 0 := perShift_injective hdet (by rw [h2, perShift_zero])
      exact hne rfl h4
    exact Set.mem_iUnion.mpr ⟨⟨(i, j, s), hij⟩, e⟩
  refine measure_mono_null h (measure_iUnion_null fun q => ?_)
  obtain ⟨⟨i, j, s⟩, hij⟩ := q
  change i ≠ j at hij
  set f : (Fin N → Plane) →ₗ[ℝ] Plane :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Plane) i -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Plane) j with hf
  have htop : LinearMap.ker f ≠ ⊤ := by
    intro htop
    set v : Plane := !₂[1, 0] with hv
    have h1 : (Pi.single i v : Fin N → Plane) ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
    have h2 : v = 0 := by
      simpa [hf, Pi.single_eq_of_ne hij.symm] using h1
    have := congrArg (fun w : Plane => w 0) h2
    simp [hv] at this
  have hker := Measure.addHaar_submodule (volume : Measure (Fin N → Plane)) _ htop
  -- translate the subspace
  set a : Fin N → Plane := Pi.single i (lv b1 b2 s) with ha
  have e : {x : Fin N → Plane | x i = x j + lv b1 b2 s} =
      (fun x => x + -a) ⁻¹' (LinearMap.ker f : Set (Fin N → Plane)) := by
    ext x
    have h1 : f (x + -a) = x i - x j - lv b1 b2 s := by
      rw [hf]
      simp only [LinearMap.sub_apply, LinearMap.proj_apply, Pi.add_apply, Pi.neg_apply, ha,
        Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, neg_zero, add_zero]
      abel
    rw [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, h1,
      sub_sub, sub_eq_zero]
  rw [e, measure_preimage_add_right]
  exact hker

/-! ### The volume lemma -/

/-- Factor attached to one step of an elimination order on the torus. -/
noncomputable def gP (b1 b2 : ℤ × ℤ) (c : Fin N → ℤ × ℤ) (γ τ : ℝ)
    (e : Fin N × List (Fin N × (ℤ × ℤ))) (x : Fin N → Plane) : ℝ≥0∞ :=
  match e.2 with
  | [q, q'] => tri γ τ (x e.1) (lifted b1 b2 x q) (lifted b1 b2 x q')
  | _ => (rc ⁻¹' {c e.1}).indicator 1 (x e.1)

noncomputable def gSP (b1 b2 : ℤ × ℤ) (e : Fin N × List (Fin N × (ℤ × ℤ)))
    (x : Fin N → Plane) : ℝ :=
  match e.2 with
  | [q, q'] => (sq (x e.1) (lifted b1 b2 x q) - 1) ^ 2 + (sq (x e.1) (lifted b1 b2 x q') - 1) ^ 2
  | _ => 0

lemma gP_of_ne (c : Fin N → ℤ × ℤ) (γ τ : ℝ) (e : Fin N × List (Fin N × (ℤ × ℤ)))
    (x : Fin N → Plane) (h : e.2.length ≠ 2) :
    gP b1 b2 c γ τ e x = (rc ⁻¹' {c e.1}).indicator 1 (x e.1) ∧ gSP b1 b2 e x = 0 := by
  obtain ⟨p, A⟩ := e
  unfold gP gSP
  match A, h with
  | [], _ => exact ⟨rfl, rfl⟩
  | [_], _ => exact ⟨rfl, rfl⟩
  | _ :: _ :: _ :: _, _ => exact ⟨rfl, rfl⟩
  | [_, _], h => exact absurd rfl h

lemma measurable_lifted (q : Fin N × (ℤ × ℤ)) :
    Measurable fun x : Fin N → Plane => lifted b1 b2 x q :=
  (measurable_pi_apply q.1).add_const _

lemma measurable_gP (c : Fin N → ℤ × ℤ) (γ τ : ℝ) (e : Fin N × List (Fin N × (ℤ × ℤ))) :
    Measurable (gP b1 b2 c γ τ e) := by
  by_cases h : e.2.length = 2
  · obtain ⟨q, q', hq⟩ := two_of_length h
    have : gP b1 b2 c γ τ e = fun x =>
        tri γ τ (x e.1) (lifted b1 b2 x q) (lifted b1 b2 x q') := by
      funext x; unfold gP; rw [hq]
    rw [this]
    exact measurable_tri γ τ (measurable_pi_apply _) (measurable_lifted _)
      (measurable_lifted _)
  · have : gP b1 b2 c γ τ e = fun x => (rc ⁻¹' {c e.1}).indicator 1 (x e.1) := by
      funext x; exact (gP_of_ne c γ τ e x h).1
    rw [this]
    exact (measurable_one.indicator (measurable_rc (measurableSet_singleton _))).comp
      (measurable_pi_apply _)

lemma gP_dep (c : Fin N → ℤ × ℤ) (γ τ : ℝ) (e : Fin N × List (Fin N × (ℤ × ℤ)))
    (x y : Fin N → Plane) (h1 : x e.1 = y e.1) (h2 : ∀ q ∈ e.2, x q.1 = y q.1) :
    gP b1 b2 c γ τ e x = gP b1 b2 c γ τ e y := by
  by_cases h : e.2.length = 2
  · obtain ⟨q, q', hq⟩ := two_of_length h
    have a1 : lifted b1 b2 x q = lifted b1 b2 y q := by
      unfold lifted; rw [h2 q (by rw [hq]; simp)]
    have a2 : lifted b1 b2 x q' = lifted b1 b2 y q' := by
      unfold lifted; rw [h2 q' (by rw [hq]; simp)]
    unfold gP
    rw [hq]
    change tri γ τ (x e.1) (lifted b1 b2 x q) (lifted b1 b2 x q') =
      tri γ τ (y e.1) (lifted b1 b2 y q) (lifted b1 b2 y q')
    rw [h1, a1, a2]
  · rw [(gP_of_ne c γ τ e x h).1, (gP_of_ne c γ τ e y h).1, h1]

/-- Edge lengths at a hexagonal point. -/
lemma hex_edges {ι : Type*} {δ : ℝ} (hδ : δ ≤ 1 / 20) {y : ι → Plane} {i : ι}
    {Q : Plane ≃ₗᵢ[ℝ] Plane} {ν : ℤ × ℤ → ι} (h : HexData δ y i Q ν) (k : Fin 6) :
    |sq (y (ν (shellE k))) (y i) - 1| ≤ 5 * δ ∧
      |sq (y (ν (shellE (k + 1)))) (y (ν (shellE k))) - 1| ≤ 5 * δ := by
  have ha := aLJ_pos
  have ha2 : 0 < aLJ ^ 2 := by positivity
  have hδ0 := h.delta_nonneg
  have key : ∀ (u v : Plane) (ε : ℝ), 0 ≤ ε → ε ≤ 2 * δ → (1 - ε) * aLJ ≤ ‖u - v‖ →
      ‖u - v‖ ≤ (1 + ε) * aLJ → |sq u v - 1| ≤ 5 * δ := by
    intro u v ε h0 h1 l1 l2
    have hε : ε ≤ 1 / 10 := by linarith
    have s1 := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1 - ε) ha.le) l1 2
    have s2 := pow_le_pow_left₀ (norm_nonneg _) l2 2
    rw [mul_pow] at s1 s2
    have t1 : (1 - ε) ^ 2 ≤ sq u v := by
      unfold sq; rw [le_div_iff₀ ha2]; exact s1
    have t2 : sq u v ≤ (1 + ε) ^ 2 := by
      unfold sq; rw [div_le_iff₀ ha2]; exact s2
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg ε]
    · nlinarith [mul_nonneg h0 (show 0 ≤ 1 / 2 - ε by linarith)]
  have hn := h.norm_nbr (shellE_mem k)
  refine ⟨key _ _ δ hδ0 (by linarith) hn.1 hn.2, ?_⟩
  have h1 := (h.near _ (shellE_mem (k + 1))).2
  have h2 := (h.near _ (shellE_mem k)).2
  have hnorm : ‖Q (ev (shellE (k + 1))) - Q (ev (shellE k))‖ = aLJ := by
    rw [← map_sub, Q.norm_map, ← ev_sub]
    exact norm_ev_unit (shellE_succ k)
  have h3 := abs_norm_sub_norm_le (y (ν (shellE (k + 1))) - y (ν (shellE k)))
    (Q (ev (shellE (k + 1))) - Q (ev (shellE k)))
  have h4 : ‖y (ν (shellE (k + 1))) - y (ν (shellE k)) -
      (Q (ev (shellE (k + 1))) - Q (ev (shellE k)))‖ ≤ 2 * δ * aLJ := by
    have e : y (ν (shellE (k + 1))) - y (ν (shellE k)) -
        (Q (ev (shellE (k + 1))) - Q (ev (shellE k))) =
        (y (ν (shellE (k + 1))) - y i - Q (ev (shellE (k + 1)))) -
          (y (ν (shellE k)) - y i - Q (ev (shellE k))) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [hnorm] at h3
  have h5 := abs_le.mp (h3.trans h4)
  exact key _ _ (2 * δ) (by linarith) le_rfl (by linarith [h5.1]) (by linarith [h5.2])

lemma sq_lifted (x : Fin N → Plane) (p q : Fin N × (ℤ × ℤ)) :
    sq (lifted b1 b2 x p) (lifted b1 b2 x q) = sq (x p.1) (lifted b1 b2 x (q.1, q.2 - p.2)) := by
  unfold sq
  congr 3
  rw [lifted_eq, lifted_eq, lifted_eq]
  change x p.1 + lv b1 b2 p.2 - (x q.1 + lv b1 b2 q.2) =
    x p.1 - (x q.1 + lv b1 b2 (q.2 - p.2))
  rw [lv_sub]; abel

set_option maxHeartbeats 1000000 in
theorem volume_bound_per (D : AuxData) (hq : QuadContact D) : ∃ A α t0 : ℝ, 0 < A ∧ 0 < α ∧
    0 < t0 ∧ ∀ t : ℝ, t0 ≤ t → ∀ (N : ℕ) (b1 b2 : ℤ × ℤ),
      b1.1 * b2.2 - b1.2 * b2.1 ≠ 0 → ∀ reps : Fin N → ℤ × ℤ,
      ∫⁻ x in Set.univ.pi (fun _ : Fin N => repDom reps),
          ENNReal.ofReal (Real.exp (-t * perExcess b1 b2 x)) ≤
        ENNReal.ofReal ((A * N / t) ^ N * (α * t) ^ 2) := by
  classical
  have ha := aLJ_pos
  have ha2 : 0 < aLJ ^ 2 := by positivity
  obtain ⟨κ, τq, hκ, hτq, hquad⟩ := hq
  set δ : ℝ := min (1 / 100) (τq / 5) with hδd
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 20 := (min_le_left _ _).trans (by norm_num)
  set τ : ℝ := 5 * δ with hτd
  have hτ1 : τ ≤ 1 / 20 := by
    have : δ ≤ 1 / 100 := min_le_left _ _
    linarith
  have hττq : τ ≤ τq := by
    have : δ ≤ τq / 5 := min_le_right _ _
    linarith
  obtain ⟨K1, hK1, hnon⟩ := nonhex_per_le D hδ hδ1
  obtain ⟨Kp, hKp, _, _, hcount⟩ := packing_all (show 0 < aLJ / 2 by positivity)
  set Kb : ℝ := Kp * (1 + (13 / 10 * aLJ) ^ 2) ^ 2 with hKbd
  have hKb : 0 ≤ Kb := by positivity
  set K3 : ℕ := ⌈2 * Kb + 1⌉₊ with hK3
  set α : ℝ := κ / 16 with hαd
  have hα : 0 < α := by positivity
  have hlim : ∀ᶠ t : ℝ in atTop, (α * t) ^ K3 * Real.exp (-(t / (2 * K1))) ≤ 1 := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (K3 : ℝ) (1 / (2 * K1))
      (by positivity)).const_mul (α ^ K3)
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (eventually_le_nhds one_pos), eventually_ge_atTop 0] with t h2 _
    rw [Real.rpow_natCast] at h2
    have e : -(1 / (2 * K1)) * t = -(t / (2 * K1)) := by ring
    rw [e, ← mul_assoc, ← mul_pow] at h2
    exact h2
  obtain ⟨t1, ht1⟩ := (hlim.and (eventually_ge_atTop (1 / α))).exists_forall_of_atTop
  set C0 : ℝ := 4 * (2 * 720 * Real.exp 81) with hC0
  have hC00 : 0 < C0 := by positivity
  refine ⟨C0 * (16 * π * aLJ ^ 2 / κ), α, max t1 1, by positivity, hα,
    lt_of_lt_of_le one_pos (le_max_right _ _), fun t ht N b1 b2 hdet reps => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ht)
  obtain ⟨hsmall, hbig⟩ := ht1 t ((le_max_left _ _).trans ht)
  have hαt : 1 ≤ α * t := by
    have := mul_le_mul_of_nonneg_left hbig hα.le
    rwa [mul_one_div_cancel hα.ne'] at this
  set γ : ℝ := t * κ / 2 with hγd
  have hγ : 0 < γ := by positivity
  set c2 : ℝ := 8 * π * aLJ ^ 2 / γ with hc2d
  set c0 : ℝ := π * aLJ ^ 2 with hc0d
  have hc2 : 0 < c2 := by positivity
  have hc00 : 0 < c0 := by positivity
  have hratio : c0 = c2 * (α * t) := by
    have := Real.pi_pos
    rw [hc0d, hc2d, hγd, hαd]
    field_simp
    ring
  set τs : ℤ × ℤ → ℤ × ℤ := perShift b1 b2 with hτs
  have hτi : Function.Injective τs := perShift_injective hdet
  -- the cells
  set M : Finset (ℤ × ℤ) := (Finset.univ : Finset (Fin N)).biUnion fun i =>
    Finset.Icc ((2 : ℤ) • reps i - (1, 1)).1 ((2 : ℤ) • reps i).1 ×ˢ
      Finset.Icc ((2 : ℤ) • reps i - (1, 1)).2 ((2 : ℤ) • reps i).2 with hMd
  have hMc : M.card ≤ 4 * N := by
    refine Finset.card_biUnion_le.trans ?_
    have : ∀ i : Fin N, (Finset.Icc ((2 : ℤ) • reps i - (1, 1)).1 ((2 : ℤ) • reps i).1 ×ˢ
        Finset.Icc ((2 : ℤ) • reps i - (1, 1)).2 ((2 : ℤ) • reps i).2).card = 4 := by
      intro i
      rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
      have e : ∀ z : ℤ, (z + 1 - (z - 1)).toNat = 2 := fun z => by omega
      simp only [Prod.fst_sub, Prod.snd_sub, e]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hM : ∀ z ∈ repDom reps, rc z ∈ M := by
    rintro z ⟨i, hz⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    have e : rc z = rc (z - ev (reps i)) + (2 : ℤ) • reps i := by
      rw [← rc_add_ev, sub_add_cancel]
    have key : ∀ s : ℝ, s ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2) → -1 ≤ ⌊2 * s⌋ ∧ ⌊2 * s⌋ ≤ 0 := by
      intro s hs
      constructor
      · rw [Int.le_floor]; push_cast; linarith [hs.1]
      · have : ⌊2 * s⌋ < 1 := by rw [Int.floor_lt]; push_cast; linarith [hs.2]
        omega
    have k1 := key _ hz.1
    have k2 := key _ hz.2
    have a1 : (rc (z - ev (reps i))).1 = ⌊2 * co1 (z - ev (reps i))⌋ := rfl
    have a2 : (rc (z - ev (reps i))).2 = ⌊2 * co2 (z - ev (reps i))⌋ := rfl
    rw [e, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, a1, a2]
    omega
  -- the data
  set box : ℤ × ℤ → Finset (ℤ × ℤ) := fun k =>
    Finset.Icc (k.1 - 4) (k.1 + 4) ×ˢ Finset.Icc (k.2 - 4) (k.2 + 4) with hbox
  have hboxc : ∀ k, (box k).card = 81 := by
    intro k
    rw [hbox]
    simp only [Finset.card_product, Int.card_Icc]
    have e : ∀ z : ℤ, (z + 4 + 1 - (z - 4)).toNat = 9 := fun z => by omega
    rw [e, e]
  set inv : ℤ × ℤ → ℤ × ℤ := fun n =>
    if h : ∃ s, (2 : ℤ) • τs s = n then h.choose else 0 with hinv
  have hinv2 : ∀ s, inv ((2 : ℤ) • τs s) = s := by
    intro s
    have h : ∃ s', (2 : ℤ) • τs s' = (2 : ℤ) • τs s := ⟨s, rfl⟩
    simp only [hinv]
    rw [dif_pos h]
    exact hτi (smul_right_injective (ℤ × ℤ) (two_ne_zero) h.choose_spec)
  set cands : (Fin N → M) → Fin N → Finset (Fin N × (ℤ × ℤ)) := fun c i =>
    ((Finset.univ ×ˢ box (c i).1).image fun jk => (jk.1, inv (jk.2 - (c jk.1).1))).filter
      fun q => (c q.1).1 + (2 : ℤ) • τs q.2 ∈ box (c i).1 with hcands
  have hcm : ∀ c i q, (c q.1).1 + (2 : ℤ) • τs q.2 ∈ box (c i).1 → q ∈ cands c i := by
    intro c i q h
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(q.1, (c q.1).1 + (2 : ℤ) • τs q.2),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩, h⟩
    rw [add_sub_cancel_left, hinv2]
  set base : Finset ((Fin N → M) × Finset (Fin N)) :=
    Finset.univ.filter fun cH => ∀ i ∈ cH.2, ∀ j ∈ cH.2, ∀ s,
      (cH.1 i).1 = (cH.1 j).1 + (2 : ℤ) • τs s → i = j ∧ s = 0 with hbase
  set fib : (Fin N → M) × Finset (Fin N) → Finset (Fin N → Fin 6 → Fin N × (ℤ × ℤ)) :=
    fun cH => Fintype.piFinset fun i => Fintype.piFinset fun _ : Fin 6 =>
      if i ∈ cH.2 then cands cH.1 i else {(i, 0)} with hfib
  set T := base.sigma fib with hT
  set S : (Σ _ : (Fin N → M) × Finset (Fin N), Fin N → Fin 6 → Fin N × (ℤ × ℤ)) →
      Set (Fin N → Plane) := fun d =>
    {x | Function.Injective (lifted b1 b2 x) ∧
      (∀ i, i ∈ d.1.2 ↔ IsHex δ (lifted b1 b2 x) (i, 0)) ∧
      (∀ i ∈ d.1.2, ∃ Q, HexData δ (lifted b1 b2 x) (i, 0) Q (fun p => d.2 i (lab p))) ∧
      ∀ i, rc (x i) = (d.1.1 i).1} with hS
  -- number of data
  have hTcard : (T.card : ℝ) ≤ ((N : ℝ) * C0) ^ N := by
    have hfibc : ∀ cH ∈ base, ((fib cH).card : ℝ) ≤ (720 * Real.exp 81) ^ N := by
      intro cH hcH
      obtain ⟨c, H⟩ := cH
      have hinj := (Finset.mem_filter.mp hcH).2
      have hcard : (fib (c, H)).card = ∏ i ∈ H, (cands c i).card ^ 6 := by
        simp only [hfib, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        rw [← Finset.prod_subset (Finset.subset_univ H)]
        · exact Finset.prod_congr rfl fun i hi => by rw [if_pos hi]
        · intro i _ hi
          rw [if_neg hi, Finset.card_singleton, one_pow]
      have hsum : ∑ i ∈ H, (cands c i).card ≤ 81 * N := by
        have h1 := Finset.card_sigma H (cands c)
        have h2 := Finset.card_eq_sum_card_fiberwise (s := H.sigma (cands c))
          (t := (Finset.univ : Finset (Fin N))) (f := fun p => p.2.1) (fun _ _ => Finset.mem_univ _)
        rw [← h1, h2]
        have h3 : ∀ j : Fin N, ((H.sigma (cands c)).filter fun p => p.2.1 = j).card ≤ 81 := by
          intro j
          rw [← hboxc (c j).1]
          refine Finset.card_le_card_of_injOn (fun p => (c p.1).1 - (2 : ℤ) • τs p.2.2)
            (fun p hp => ?_) (fun p hp q hq e => ?_)
          · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
            obtain ⟨_, hp3⟩ := Finset.mem_sigma.mp hp1
            have h4 := (Finset.mem_filter.mp hp3).2
            rw [hp2] at h4
            change (c p.1).1 - (2 : ℤ) • τs p.2.2 ∈ box (c j).1
            simp only [hbox, Finset.mem_product, Finset.mem_Icc, Prod.fst_add, Prod.snd_add,
              Prod.fst_sub, Prod.snd_sub] at h4 ⊢
            omega
          · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
            obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
            have e' : (c p.1).1 = (c q.1).1 + (2 : ℤ) • τs (p.2.2 - q.2.2) := by
              have e0 : (c p.1).1 - (2 : ℤ) • τs p.2.2 = (c q.1).1 - (2 : ℤ) • τs q.2.2 := e
              rw [hτs] at e0 ⊢
              rw [perShift_sub, smul_sub, ← add_sub_assoc, add_sub_right_comm, ← e0,
                sub_add_cancel]
            obtain ⟨a1, a2⟩ := hinj p.1 (Finset.mem_sigma.mp hp1).1 q.1
              (Finset.mem_sigma.mp hq1).1 _ e'
            obtain ⟨p1, p2, p3⟩ := p
            obtain ⟨q1, q2, q3⟩ := q
            simp only at a1 a2 hp2 hq2
            subst a1
            rw [sub_eq_zero] at a2
            subst a2
            rw [hp2, hq2]
        refine (Finset.sum_le_sum fun j _ => h3 j).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      have h6 : ∀ m : ℕ, (m : ℝ) ^ 6 ≤ 720 * Real.exp m := by
        intro m
        have h := Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) 6
        have e : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
        rw [e, div_le_iff₀ (by norm_num : (0:ℝ) < 720), mul_comm] at h
        exact h
      rw [hcard]
      push_cast
      have h7 : ∏ i ∈ H, ((cands c i).card : ℝ) ^ 6 ≤
          ∏ i ∈ H, (720 * Real.exp ((cands c i).card : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => h6 _
      refine h7.trans ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, mul_pow,
        ← Real.exp_nat_mul]
      refine mul_le_mul (pow_le_pow_right₀ (by norm_num) ?_) (Real.exp_le_exp.mpr ?_)
        (Real.exp_pos _).le (by positivity)
      · exact (Finset.card_le_univ H).trans (by rw [Fintype.card_fin])
      · have : ((∑ i ∈ H, (cands c i).card : ℕ) : ℝ) ≤ ((81 * N : ℕ) : ℝ) := by
          exact_mod_cast hsum
        push_cast at this
        linarith
    have hbasec : (base.card : ℝ) ≤ (4 * (N : ℝ)) ^ N * 2 ^ N := by
      have h1 : base.card ≤ Fintype.card ((Fin N → M) × Finset (Fin N)) := Finset.card_le_univ _
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_finset, Fintype.card_coe,
        Fintype.card_fin] at h1
      have h2 : (base.card : ℝ) ≤ (M.card : ℝ) ^ N * 2 ^ N := by exact_mod_cast h1
      refine h2.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ N) (by positivity))
      exact_mod_cast hMc
    have h2 : (T.card : ℝ) = ∑ cH ∈ base, ((fib cH).card : ℝ) := by
      rw [hT, Finset.card_sigma]
      push_cast
      rfl
    rw [h2]
    refine (Finset.sum_le_sum hfibc).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hbasec (by positivity)).trans (le_of_eq ?_)
    rw [← mul_pow, ← mul_pow]
    congr 1
    rw [hC0]; ring
  -- one datum
  have hpiece : ∀ d ∈ T, ∫⁻ x in S d, ENNReal.ofReal (Real.exp (-t * perExcess b1 b2 x)) ≤
      ENNReal.ofReal (c2 ^ N * (α * t) ^ 2) := by
    rintro ⟨⟨c, H⟩, ν⟩ _
    rcases (S ⟨(c, H), ν⟩).eq_empty_or_nonempty with hempty | ⟨x0, hx0⟩
    · rw [hempty, Measure.restrict_empty, lintegral_zero_measure]; exact zero_le
    obtain ⟨hx0i, hx0H, hx0r, hx0c⟩ := hx0
    set B := Finset.univ \ H with hB
    have hnear : ∀ i ∈ H, ∀ k, ν i k ≠ (i, 0) ∧
        ‖lifted b1 b2 x0 (ν i k) - x0 i‖ ≤ 13 / 10 * aLJ := by
      intro i hi k
      obtain ⟨Q, hQ⟩ := hx0r i hi
      have h1 := (hQ.near _ (shellE_mem k)).1
      have h2 := hQ.nbr_within hδ1 (shellE_mem k)
      rw [lab_shellE] at h1 h2
      rw [lifted_zero] at h2
      exact ⟨h1, h2⟩
    have hsym : ∀ i ∈ H, ∀ k, (ν i k).1 ∈ H → ∃ m, ν (ν i k).1 m = (i, -(ν i k).2) := by
      intro i hi k hj
      obtain ⟨Q, hQ⟩ := hx0r _ hj
      have h1 := (hnear i hi k).2
      set j := (ν i k).1 with hjd
      set g := (ν i k).2 with hgd
      have hjg : ν i k = (j, g) := rfl
      have hne : (i, -g) ≠ (j, (0 : ℤ × ℤ)) := by
        intro e
        rw [Prod.mk.injEq, neg_eq_zero] at e
        refine (hnear i hi k).1 ?_
        rw [hjg, ← e.1, e.2]
      have hd : ‖lifted b1 b2 x0 (i, -g) - lifted b1 b2 x0 (j, 0)‖ ≤ 13 / 10 * aLJ := by
        have e : lifted b1 b2 x0 (i, -g) - lifted b1 b2 x0 (j, 0) =
            -(lifted b1 b2 x0 (ν i k) - x0 i) := by
          rw [hjg, lifted_zero, lifted_eq, lifted_eq]
          change x0 i + lv b1 b2 (-g) - x0 j = -(x0 j + lv b1 b2 g - x0 i)
          rw [lv_neg]; abel
        rw [e, norm_neg]; exact h1
      obtain ⟨p, _, hp⟩ := hQ.cover _ hne hd
      exact ⟨lab p, hp⟩
    have hexit : ∀ S' ⊆ H, S'.Nonempty → (∃ i ∈ S', ∃ k, (ν i k).1 ∉ S') ∨ S' = Finset.univ := by
      intro S' hS' hne
      by_cases huniv : S' = Finset.univ
      · exact Or.inr huniv
      refine Or.inl ?_
      obtain ⟨z, hz⟩ : ∃ z, z ∉ S' := by
        by_contra h
        push Not at h
        exact huniv (Finset.eq_univ_iff_forall.mpr h)
      -- the lifted point of `S'` closest to `z`
      obtain ⟨i0, hi0⟩ := hne
      set f : Fin N × (ℤ × ℤ) → ℝ := fun q => ‖x0 z - lifted b1 b2 x0 q‖ with hf
      set F : Set (Fin N × (ℤ × ℤ)) := {q | q.1 ∈ S' ∧ f q ≤ f (i0, 0)} with hF
      have hFfin : F.Finite := by
        have h1 := (summable_per hdet x0 (x0 z))
        obtain ⟨Kd, hKd, hsb⟩ := shift_bound hdet
        set D : ℝ := ∑ j, ‖x0 z - x0 j‖ with hD
        set Bd : ℤ := ⌈Kd * (D + f (i0, 0)) ^ 2⌉ with hBd
        refine Set.Finite.subset (Set.finite_univ.prod
          ((Set.finite_Icc (-Bd) Bd).prod (Set.finite_Icc (-Bd) Bd))) (fun q hq => ?_)
        refine ⟨Set.mem_univ _, ?_⟩
        have h2 : ‖lv b1 b2 q.2‖ ≤ D + f (i0, 0) := by
          have e : lv b1 b2 q.2 = (x0 z - x0 q.1) - (x0 z - lifted b1 b2 x0 q) := by
            rw [lifted_eq]; abel
          rw [e]
          refine (norm_sub_le _ _).trans (add_le_add ?_ hq.2)
          exact Finset.single_le_sum (f := fun j => ‖x0 z - x0 j‖) (fun _ _ => norm_nonneg _)
            (Finset.mem_univ _)
        have h3 := (hsb q.2).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) h2 2) hKd.le)
        have key : ∀ w : ℤ, (w : ℝ) ^ 2 ≤ Kd * (D + f (i0, 0)) ^ 2 → w ∈ Set.Icc (-Bd) Bd := by
          intro w hw
          have h4 : |(w : ℝ)| ≤ (w : ℝ) ^ 2 := by
            rcases eq_or_ne w 0 with h | h
            · simp [h]
            have h5 : (1 : ℝ) ≤ |(w : ℝ)| := by exact_mod_cast Int.one_le_abs h
            rw [← sq_abs]; exact le_self_pow₀ h5 two_ne_zero
          have h6 := h4.trans (hw.trans (Int.le_ceil _))
          have h7 : |w| ≤ Bd := by exact_mod_cast h6
          exact abs_le.mp h7
        exact ⟨key _ (by linarith [sq_nonneg (q.2.2 : ℝ)]),
          key _ (by linarith [sq_nonneg (q.2.1 : ℝ)])⟩
      obtain ⟨q, hqF, hqmin⟩ := Set.exists_min_image F f hFfin
        ⟨(i0, 0), hi0, le_rfl⟩
      obtain ⟨i, s⟩ := q
      have hiS : i ∈ S' := hqF.1
      refine ⟨i, hiS, ?_⟩
      obtain ⟨Q, hQ⟩ := hx0r i (hS' hiS)
      have hQs := hQ.translate s
      rw [tr_apply, zero_add] at hQs
      by_cases hclose : f (i, s) ≤ 13 / 10 * aLJ
      · have hne' : (z, (0 : ℤ × ℤ)) ≠ (i, s) := by
          intro e
          rw [Prod.mk.injEq] at e
          exact hz (e.1 ▸ hiS)
        obtain ⟨p, hp, hν⟩ := hQs.cover _ hne' (by rw [lifted_zero]; exact hclose)
        refine ⟨lab p, ?_⟩
        have h1 := congrArg Prod.fst hν
        change (ν i (lab p)).1 = z at h1
        rw [h1]; exact hz
      · -- some neighbour is closer
        have hd : 13 / 10 * aLJ < f (i, s) := not_le.mp hclose
        have hd0 : 0 < f (i, s) := lt_trans (by positivity) hd
        set v : Plane := (f (i, s))⁻¹ • (x0 z - lifted b1 b2 x0 (i, s)) with hv
        have hvn : ‖v‖ = 1 := by
          rw [hv, norm_smul, norm_inv, Real.norm_of_nonneg hd0.le]
          exact inv_mul_cancel₀ hd0.ne'
        obtain ⟨p, hp, hin⟩ := exists_shell_inner (v := Q.symm v) (by rw [Q.symm.norm_map, hvn])
        have hin' : Real.sqrt 3 / 2 * aLJ ≤ inner ℝ (Q (ev p)) v := by
          have := Q.inner_map_map (ev p) (Q.symm v)
          rw [Q.apply_symm_apply] at this
          rw [this]; exact hin
        refine ⟨lab p, fun hmem => ?_⟩
        set w := lifted b1 b2 x0 (tr s (ν i (lab p))) - lifted b1 b2 x0 (i, s) with hw
        have herr := (hQs.near p hp).2
        have h1 : inner ℝ (Q (ev p)) v - δ * aLJ ≤ inner ℝ w v := by
          have h2 := abs_real_inner_le_norm (w - Q (ev p)) v
          rw [hvn, mul_one, inner_sub_left] at h2
          have := abs_le.mp (h2.trans herr)
          linarith [this.1]
        have h3 : (4 : ℝ) / 5 ≤ Real.sqrt 3 / 2 := by
          have : (8 : ℝ) / 5 ≤ Real.sqrt 3 := by
            rw [show (8 : ℝ) / 5 = Real.sqrt ((8 / 5) ^ 2) from
              (Real.sqrt_sq (by norm_num)).symm]
            exact Real.sqrt_le_sqrt (by norm_num)
          linarith
        have h4 : (3 : ℝ) / 4 * aLJ ≤ inner ℝ w v := by
          have a1 := mul_le_mul_of_nonneg_right h3 ha.le
          have a2 := mul_le_mul_of_nonneg_right hδ1 ha.le
          linarith
        have hwn : ‖w‖ ≤ 21 / 20 * aLJ := by
          refine (hQs.norm_nbr hp).2.trans (mul_le_mul_of_nonneg_right (by linarith) ha.le)
        have h5 : inner ℝ w (x0 z - lifted b1 b2 x0 (i, s)) = f (i, s) * inner ℝ w v := by
          rw [hv, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul]
        have h6 : f (tr s (ν i (lab p))) < f (i, s) := by
          have e : x0 z - lifted b1 b2 x0 (tr s (ν i (lab p))) =
              (x0 z - lifted b1 b2 x0 (i, s)) - w := by rw [hw]; abel
          refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hd0.le two_ne_zero).mp ?_
          rw [e, norm_sub_sq_real, real_inner_comm, h5]
          change f (i, s) ^ 2 - 2 * (f (i, s) * inner ℝ w v) + ‖w‖ ^ 2 < f (i, s) ^ 2
          have h7 := pow_le_pow_left₀ (norm_nonneg _) hwn 2
          have h8 := mul_le_mul_of_nonneg_left h4 hd0.le
          have h9 := mul_lt_mul_of_pos_right hd (show 0 < 3 / 2 * aLJ by positivity)
          have h10 : (21 / 20 * aLJ) ^ 2 < 13 / 10 * aLJ * (3 / 2 * aLJ) := by
            have : 0 < aLJ * aLJ := by positivity
            nlinarith
          linarith
        have h11 : tr s (ν i (lab p)) ∈ F := ⟨hmem, (h6.le).trans hqF.2⟩
        exact absurd (hqmin _ h11) (not_le.mpr h6)
    obtain ⟨L, hL, hall, hcost⟩ := Per.elimination (H := H) (ν := ν)
      (fun i hi k => (hnear i hi k).1) hsym hexit
    have hbd : ((H.filter fun i => ∃ k, (ν i k).1 ∉ H).card : ℝ) ≤ Kb * B.card := by
      set Fs : Fin N → Finset (Fin N) := fun j =>
        Finset.univ.filter fun i => i ∈ H ∧ ∃ g, ‖x0 i - lifted b1 b2 x0 (j, g)‖ ≤
          13 / 10 * aLJ with hFs
      have hsub : (H.filter fun i => ∃ k, (ν i k).1 ∉ H) ⊆ B.biUnion Fs := by
        intro i hi
        obtain ⟨hiH, k, hk⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_biUnion.mpr
          ⟨(ν i k).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiH, (ν i k).2, ?_⟩
        rw [norm_sub_rev]; exact (hnear i hiH k).2
      have hFc : ∀ j ∈ B, ((Fs j).card : ℝ) ≤ Kb := by
        intro j _
        have hch : ∀ i : Fin N, ∃ g : ℤ × ℤ, i ∈ Fs j →
            ‖x0 i - lifted b1 b2 x0 (j, g)‖ ≤ 13 / 10 * aLJ := by
          intro i
          by_cases h : i ∈ Fs j
          · obtain ⟨g, hg⟩ := (Finset.mem_filter.mp h).2.2
            exact ⟨g, fun _ => hg⟩
          · exact ⟨0, fun h' => absurd h' h⟩
        choose g hg using hch
        set y : Fin N → Plane := fun i => x0 i - lv b1 b2 (g i) with hy
        refine hcount (Fs j) y (fun k hk l hl hkl => ?_) (x0 j) _ (by positivity)
          (fun k hk => ?_)
        · have h1 : y k - y l = -(lifted b1 b2 x0 (l, g k - g l) - x0 k) := by
            simp only [hy, lifted_eq, lv_sub]; abel
          rw [h1, norm_neg]
          have hkH := (Finset.mem_filter.mp hk).2.1
          obtain ⟨Q, hQ⟩ := hx0r k hkH
          have hne : (l, g k - g l) ≠ (k, (0 : ℤ × ℤ)) := fun e =>
            hkl (Prod.mk.inj e).1.symm
          have h2 := hQ.dist_lower hδ1 hne
          rw [lifted_zero] at h2
          have h3 := mul_le_mul_of_nonneg_right hδ1 ha.le
          linarith
        · have h1 : y k - x0 j = x0 k - lifted b1 b2 x0 (j, g k) := by
            simp only [hy, lifted_eq]; abel
          rw [h1]; exact hg k hk
      have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h2 : ((H.filter fun i => ∃ k, (ν i k).1 ∉ H).card : ℝ) ≤
          ∑ j ∈ B, ((Fs j).card : ℝ) := by exact_mod_cast h1
      have h3 := Finset.sum_le_sum hFc
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at h3
      exact h2.trans h3
    have hcostB : Per.cost L ≤ K3 * B.card + 2 := by
      have h1 : (Per.cost L : ℝ) ≤ (2 * Kb + 1) * B.card + 2 := by
        have h2 : (Per.cost L : ℝ) ≤ 2 * ((H.filter fun i => ∃ k, (ν i k).1 ∉ H).card : ℝ) +
            B.card + 2 := by
          exact_mod_cast hcost
        linarith
      have h3 := mul_le_mul_of_nonneg_right (Nat.le_ceil (2 * Kb + 1))
        (Nat.cast_nonneg (α := ℝ) B.card)
      have h4 : (Per.cost L : ℝ) ≤ (K3 : ℝ) * B.card + 2 := by rw [hK3]; linarith
      exact_mod_cast h4
    set cz : Fin N → ℤ × ℤ := fun i => (c i).1 with hcz
    set g := gP b1 b2 cz γ τ with hg
    have hpt : ∀ x ∈ S ⟨(c, H), ν⟩,
        ENNReal.ofReal (Real.exp (-t * perExcess b1 b2 x)) ≤
        ENNReal.ofReal (Real.exp (-(t / (2 * K1) * B.card))) * (L.map fun e => g e x).prod := by
      rintro x ⟨hxi, hxH, hxr, hxc⟩
      set w : Fin N → Fin N × (ℤ × ℤ) → ℝ := fun p b => if b = (p, 0) then 0 else
        V ‖x p - lifted b1 b2 x b‖ - hf D (x p - lifted b1 b2 x b) with hw
      have hadj : ∀ p b, Per.Adj H ν p b → |sq (x p) (lifted b1 b2 x b) - 1| ≤ τ ∧ b ≠ (p, 0) := by
        intro p b hA
        have sqc : ∀ u v : Plane, sq u v = sq v u := fun u v => by
          unfold sq; rw [norm_sub_rev]
        have hedge : ∀ h ∈ H, ∀ k,
            |sq (lifted b1 b2 x (ν h k)) (x h) - 1| ≤ τ ∧
            |sq (lifted b1 b2 x (ν h (k + 1))) (lifted b1 b2 x (ν h k)) - 1| ≤ τ ∧
            ν h k ≠ (h, 0) ∧ ν h (k + 1) ≠ ν h k := by
          intro h hh k
          obtain ⟨Q, hQ⟩ := hxr h hh
          have h1 := hex_edges hδ1 hQ k
          simp only [lab_shellE] at h1
          rw [lifted_zero] at h1
          have h2 := (hQ.near _ (shellE_mem k)).1
          rw [lab_shellE] at h2
          refine ⟨h1.1, h1.2, h2, fun e => ?_⟩
          have h3 := hQ.label_injOn hδ1 (shellE_mem (k + 1)) (shellE_mem k) (by
            change ν h (lab (shellE (k + 1))) = ν h (lab (shellE k))
            rw [lab_shellE, lab_shellE, e])
          have h4 := congrArg lab h3
          rw [lab_shellE, lab_shellE] at h4
          exact (show ∀ k : Fin 6, k + 1 ≠ k by decide) k h4
        rcases hA with ⟨hp, k, hb⟩ | ⟨hb, k, hk⟩ | ⟨h, hh, k, g', hr⟩
        · obtain ⟨e1, _, e3, _⟩ := hedge p hp k
          rw [hb]
          exact ⟨by rw [sqc]; exact e1, e3⟩
        · obtain ⟨e1, _, e3, _⟩ := hedge b.1 hb k
          rw [← hk] at e1 e3
          have e : sq (x p) (lifted b1 b2 x b) = sq (lifted b1 b2 x (p, -b.2)) (x b.1) := by
            unfold sq
            congr 3
            rw [lifted_eq, lifted_eq]
            change x p - (x b.1 + lv b1 b2 b.2) = x p + lv b1 b2 (-b.2) - x b.1
            rw [lv_neg]; abel
          refine ⟨e ▸ e1, fun c => e3 ?_⟩
          rw [c]
          exact Prod.ext rfl neg_zero
        · obtain ⟨_, e2, _, e4⟩ := hedge h hh k
          have key : ∀ (u v : Fin N × (ℤ × ℤ)), (p, (0 : ℤ × ℤ)) = Per.shift g' u →
              b = Per.shift g' v → sq (x p) (lifted b1 b2 x b) =
                sq (lifted b1 b2 x u) (lifted b1 b2 x v) := by
            intro u v hu hv
            have a1 : x p = lifted b1 b2 x u + lv b1 b2 g' := by
              have h1 := congrArg (lifted b1 b2 x) hu
              rw [lifted_zero] at h1
              rw [h1, lifted_eq, lifted_eq]
              change x u.1 + lv b1 b2 (u.2 + g') = x u.1 + lv b1 b2 u.2 + lv b1 b2 g'
              rw [lv_add]; abel
            have a2 : lifted b1 b2 x b = lifted b1 b2 x v + lv b1 b2 g' := by
              rw [hv, lifted_eq, lifted_eq]
              change x v.1 + lv b1 b2 (v.2 + g') = x v.1 + lv b1 b2 v.2 + lv b1 b2 g'
              rw [lv_add]; abel
            unfold sq
            rw [a1, a2, add_sub_add_right_eq_sub]
          have hne : b ≠ (p, 0) := by
            intro c
            have inj : Function.Injective (Per.shift g' : Fin N × (ℤ × ℤ) → _) := by
              intro a a' h
              simp only [Per.shift, Prod.mk.injEq, add_left_inj] at h
              exact Prod.ext h.1 h.2
            rcases hr with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact e4 (inj (hu.symm.trans (c.symm.trans hv))).symm
            · exact e4 (inj (hv.symm.trans (c.symm.trans hu)))
          refine ⟨?_, hne⟩
          rcases hr with ⟨hu, hv⟩ | ⟨hv, hu⟩
          · rw [key _ _ hu hv, sqc]; exact e2
          · rw [key _ _ hu hv]; exact e2
      have hfac : ∀ e ∈ L, g e x = ENNReal.ofReal (Real.exp (-γ * gSP b1 b2 e x)) ∧
          κ * gSP b1 b2 e x ≤
            (if e.2.length = 2 then (e.2.map (w e.1)).sum else 0) := by
        intro e he
        by_cases h2 : e.2.length = 2
        swap
        · obtain ⟨g1, g2⟩ := gP_of_ne (b1 := b1) (b2 := b2) cz γ τ e x h2
          rw [hg, g1, g2, if_neg h2]
          refine ⟨?_, by simp⟩
          rw [Set.indicator_of_mem (show x e.1 ∈ rc ⁻¹' {cz e.1} from hxc e.1)]
          simp
        obtain ⟨p, A⟩ := e
        rcases hL.good _ he with h | ⟨q, h⟩ | ⟨q, q', h, _, a1, a2, a3⟩
        · simp only at h h2; rw [h] at h2; simp at h2
        · simp only at h h2; rw [h] at h2; simp at h2
        simp only at h h2
        subst h
        obtain ⟨b1', n1⟩ := hadj _ _ a1
        obtain ⟨b2', n2⟩ := hadj _ _ a2
        obtain ⟨b3', _⟩ := hadj _ _ a3
        rw [← sq_lifted] at b3'
        constructor
        · change tri γ τ (x p) (lifted b1 b2 x q) (lifted b1 b2 x q') = _
          unfold tri
          rw [if_pos ⟨b3', b1', b2'⟩]
          rfl
        · have hw' : ∀ r : Fin N × (ℤ × ℤ), r ≠ (p, 0) →
              |sq (x p) (lifted b1 b2 x r) - 1| ≤ τ →
              κ * (sq (x p) (lifted b1 b2 x r) - 1) ^ 2 ≤ w p r := by
            intro r hr1 hr
            have e1 : V ‖x p - lifted b1 b2 x r‖ = W (sq (x p) (lifted b1 b2 x r)) :=
              V_eq_W (by unfold sq; field_simp)
            have e2 : hf D (x p - lifted b1 b2 x r) =
                D.main.f (sq (x p) (lifted b1 b2 x r)) := rfl
            simp only [hw]
            rw [if_neg hr1, e1, e2]
            exact hquad _ (hr.trans hττq)
          have w1 := hw' q n1 b1'
          have w2 := hw' q' n2 b2'
          change κ * ((sq (x p) (lifted b1 b2 x q) - 1) ^ 2 +
            (sq (x p) (lifted b1 b2 x q') - 1) ^ 2) ≤ _
          rw [if_pos (show (p, [q, q']).2.length = 2 from rfl)]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          linarith
      have hprod : ∀ l : Per.PList N (ℤ × ℤ),
          (∀ e ∈ l, g e x = ENNReal.ofReal (Real.exp (-γ * gSP b1 b2 e x))) →
          (l.map fun e => g e x).prod =
            ENNReal.ofReal (Real.exp (-γ * (l.map fun e => gSP b1 b2 e x).sum)) := by
        intro l
        induction l with
        | nil => simp
        | cons e l ih =>
          intro h
          rw [List.map_cons, List.prod_cons, h e (by simp),
            ih (fun e' he' => h e' (List.mem_cons_of_mem _ he')), List.map_cons, List.sum_cons,
            mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [hprod L (fun e he => (hfac e he).1), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      -- energy bounds
      have hpair := pair_le_perExcess D hdet x hxi
      have hw0 : ∀ p b, 0 ≤ w p b := by
        intro p b
        simp only [hw]
        split
        · exact le_rfl
        rename_i h
        refine sub_nonneg.mpr (hf_le D (sub_ne_zero.mpr fun e => h (hxi ?_)))
        rw [← e, lifted_zero]
      have hsw : ∀ p, Summable (w p) := by
        intro p
        refine summable_of_sum_le (c := 2 * perExcess b1 b2 x) (fun b => hw0 p b) (fun T' => ?_)
        refine le_trans ?_ (hpair T')
        exact Finset.single_le_sum (f := fun i => ∑ q ∈ T', w i q)
          (fun i _ => Finset.sum_nonneg fun q _ => hw0 i q) (Finset.mem_univ p)
      set Wf : Fin N → Fin N → ℝ := fun i j => ∑' s : ℤ × ℤ, w i (j, s) with hWf
      have hsw2 : ∀ i j, Summable fun s : ℤ × ℤ => w i (j, s) := fun i j =>
        (hsw i).comp_injective (i := fun s : ℤ × ℤ => (j, s)) (fun _ _ e => (Prod.mk.inj e).2)
      have hWf0 : ∀ i j, 0 ≤ Wf i j := fun i j => tsum_nonneg fun s => hw0 _ _
      have hWfs : ∀ i j, Wf i j = Wf j i := by
        intro i j
        simp only [hWf]
        rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq (fun s => w j (i, s))]
        refine tsum_congr fun s => ?_
        rw [Equiv.neg_apply]
        have hiff : (j, s) = (i, (0 : ℤ × ℤ)) ↔ (i, -s) = (j, (0 : ℤ × ℤ)) := by
          refine ⟨fun h => ?_, fun h => ?_⟩
          · obtain ⟨h1, h2⟩ := Prod.mk.inj h
            rw [h1, h2, neg_zero]
          · obtain ⟨h1, h2⟩ := Prod.mk.inj h
            rw [← h1, neg_eq_zero.mp h2]
        have hvec : x j - lifted b1 b2 x (i, -s) = -(x i - lifted b1 b2 x (j, s)) := by
          rw [lifted_eq, lifted_eq]
          change x j - (x i + lv b1 b2 (-s)) = -(x i - (x j + lv b1 b2 s))
          rw [lv_neg]; abel
        simp only [hw, ← hiff, hvec, norm_neg, hf_neg]
      have hwW : ∀ (p : Fin N) (A : Finset (Fin N × (ℤ × ℤ))) (S' : Finset (Fin N)),
          (∀ b ∈ A, b.1 ∈ S') → (∀ b ∈ A, b.1 ≠ p) → ∑ b ∈ A, w p b ≤ ∑ j ∈ S', Wf p j := by
        intro p A S' hA _
        rw [← Finset.sum_fiberwise_of_maps_to hA]
        refine Finset.sum_le_sum fun j _ => ?_
        have e : ∑ b ∈ A.filter (fun b => b.1 = j), w p b =
            ∑ s ∈ (A.filter (fun b => b.1 = j)).image Prod.snd, w p (j, s) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun b hb => ?_
            rw [← (Finset.mem_filter.mp hb).2]
          · intro a ha' b hb e
            exact Prod.ext ((Finset.mem_filter.mp ha').2.trans
              (Finset.mem_filter.mp hb).2.symm) e
        rw [e]
        exact (hsw2 p j).sum_le_tsum _ (fun s _ => hw0 _ _)
      have hsle := hL.sum_le w Wf hWf0 hWfs hwW
      have huniv : (Per.placed L).toFinset = Finset.univ := by
        ext i; simp [hall i]
      rw [huniv] at hsle
      have hrow : ∀ i, ∑ j, Wf i j = ∑' q, w i q := by
        intro i
        rw [(hsw i).tsum_prod' (fun j => hsw2 i j), tsum_fintype]
      have htot : ∑ i, ∑ j, Wf i j ≤ 2 * perExcess b1 b2 x := by
        simp only [hrow]
        have h1 : HasSum (fun q => ∑ i, w i q) (∑ i, ∑' q, w i q) :=
          hasSum_sum fun i _ => (hsw i).hasSum
        rw [← h1.tsum_eq]
        refine h1.summable.tsum_le_of_sum_le fun T' => ?_
        rw [Finset.sum_comm]
        exact hpair T'
      have hS2 : κ * (L.map fun e => gSP b1 b2 e x).sum ≤ perExcess b1 b2 x := by
        have h1 : (L.map fun e => κ * gSP b1 b2 e x).sum ≤ (L.map fun e =>
            if e.2.length = 2 then (e.2.map (w e.1)).sum else 0).sum :=
          List.sum_le_sum fun e he => (hfac e he).2
        rw [List.sum_map_mul_left] at h1
        linarith
      have hBx : (B.card : ℝ) ≤ K1 * perExcess b1 b2 x := by
        have h1 := hnon N b1 b2 hdet x hxi
        have e : (Finset.univ.filter fun i => ¬ IsHex δ (lifted b1 b2 x) (i, 0)) = B := by
          ext i
          simp only [hB, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact not_congr (hxH i).symm
        rwa [e] at h1
      have h3 : t / (2 * K1) * B.card ≤ t / 2 * perExcess b1 b2 x := by
        have := mul_le_mul_of_nonneg_left hBx (show 0 ≤ t / (2 * K1) by positivity)
        have e : t / (2 * K1) * (K1 * perExcess b1 b2 x) = t / 2 * perExcess b1 b2 x := by
          field_simp
        linarith
      have h4 : γ * (L.map fun e => gSP b1 b2 e x).sum ≤ t / 2 * perExcess b1 b2 x := by
        have := mul_le_mul_of_nonneg_left hS2 (show 0 ≤ t / 2 by positivity)
        have e : γ * (L.map fun e => gSP b1 b2 e x).sum =
            t / 2 * (κ * (L.map fun e => gSP b1 b2 e x).sum) := by rw [hγd]; ring
        linarith
      linarith
    -- integration
    have hgm : ∀ e, Measurable (g e) := fun e => measurable_gP cz γ τ e
    have hPm : Measurable fun x => (L.map fun e => g e x).prod := Per.measurable_prod_list g hgm L
    have hfm : Measurable fun x : Fin N → Plane =>
        ENNReal.ofReal (Real.exp (-t * perExcess b1 b2 x)) :=
      (Real.measurable_exp.comp ((measurable_perExcess hdet).const_mul (-t))).ennreal_ofReal
    have h1 : ∫⁻ x in S ⟨(c, H), ν⟩, ENNReal.ofReal (Real.exp (-t * perExcess b1 b2 x)) ≤
        ∫⁻ x, ENNReal.ofReal (Real.exp (-(t / (2 * K1) * B.card))) *
          (L.map fun e => g e x).prod := by
      have hmeas := hPm.const_mul (ENNReal.ofReal (Real.exp (-(t / (2 * K1) * B.card))))
      refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral (S ⟨(c, H), ν⟩) _)
      exact (ae_restrict_iff (measurableSet_le hfm hmeas)).mpr (ae_of_all _ hpt)
    have h2 := Per.lintegral_prod_le (α := Plane) hL hall g hgm (gP_dep cz γ τ)
      (fun e => if e.2.length = 2 then ENNReal.ofReal c2 else ENNReal.ofReal c0) (by
        intro e he x
        by_cases h2 : e.2.length = 2
        · rw [if_pos h2]
          obtain ⟨q, q', hqq⟩ := two_of_length h2
          have hne : ∀ r ∈ e.2, r.1 ≠ e.1 := (hL.mem_placed e he).2.2
          have hlv : ∀ (z : Plane) (r : Fin N × (ℤ × ℤ)), r ∈ e.2 →
              lifted b1 b2 (Function.update x e.1 z) r = lifted b1 b2 x r := by
            intro z r hr
            unfold lifted
            rw [Function.update_of_ne (hne r hr)]
          have e1 : ∀ z, g e (Function.update x e.1 z) =
              tri γ τ z (lifted b1 b2 x q) (lifted b1 b2 x q') := by
            intro z
            rw [hg]; unfold gP; rw [hqq]
            change tri γ τ (Function.update x e.1 z e.1)
              (lifted b1 b2 (Function.update x e.1 z) q)
              (lifted b1 b2 (Function.update x e.1 z) q') = _
            rw [Function.update_self, hlv z q (by rw [hqq]; simp),
              hlv z q' (by rw [hqq]; simp)]
          simp only [e1]
          exact lintegral_tri hγ hτ1 _ _
        · rw [if_neg h2]
          have e1 : ∀ z, g e (Function.update x e.1 z) = (rc ⁻¹' {cz e.1}).indicator 1 z := by
            intro z
            rw [hg, (gP_of_ne cz γ τ e _ h2).1, Function.update_self]
          simp only [e1]
          rw [lintegral_indicator_one (measurable_rc (measurableSet_singleton _))]
          exact volume_rc _)
    rw [lintegral_const_mul _ hPm] at h1
    refine h1.trans ((mul_le_mul_right h2 _).trans ?_)
    have hpb : (L.map fun e => if e.2.length = 2 then ENNReal.ofReal c2 else ENNReal.ofReal c0).prod
        = ENNReal.ofReal c2 ^ (L.countP fun e => e.2.length = 2) *
          ENNReal.ofReal c0 ^ Per.cost L := by
      have : ∀ l : Per.PList N (ℤ × ℤ),
          (l.map fun e => if e.2.length = 2 then ENNReal.ofReal c2 else ENNReal.ofReal c0).prod
            = ENNReal.ofReal c2 ^ (l.countP fun e => e.2.length = 2) *
              ENNReal.ofReal c0 ^ Per.cost l := by
        intro l
        induction l with
        | nil => simp [Per.cost]
        | cons e l ih =>
          have hc : Per.cost (e :: l) = Per.cost l + (if e.2.length = 2 then 0 else 1) := by
            unfold Per.cost
            rw [List.countP_cons]
            by_cases h : e.2.length = 2 <;> simp [h]
          rw [List.map_cons, List.prod_cons, ih, hc, List.countP_cons]
          by_cases h : e.2.length = 2
          · simp only [h, if_true, decide_true, add_zero, pow_succ]; ring
          · simp only [h, if_false, decide_false, Bool.false_eq_true, add_zero, pow_succ]; ring
      exact this L
    rw [hpb, ← ENNReal.ofReal_pow hc2.le, ← ENNReal.ofReal_pow hc00.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    set n2 := L.countP fun e => e.2.length = 2 with hn2
    have hlen : L.length = N := by
      have h1 : (Per.placed L).toFinset = Finset.univ := by ext i; simp [hall i]
      have h2 := List.toFinset_card_of_nodup hL.nodup
      rw [h1, Finset.card_univ, Fintype.card_fin, Per.placed, List.length_map] at h2
      exact h2.symm
    have hsplit : n2 + Per.cost L = N := by
      have h1 := List.length_eq_countP_add_countP (l := L) (fun e => decide (e.2.length = 2))
      have h2 : Per.cost L = L.countP fun e => decide ¬(decide (e.2.length = 2)) = true := by
        unfold Per.cost
        exact List.countP_congr fun e _ => by simp
      have h3 : n2 = L.countP fun e => decide (e.2.length = 2) := hn2
      omega
    have e1 : c2 ^ n2 * c0 ^ Per.cost L = c2 ^ N * (α * t) ^ Per.cost L := by
      rw [hratio, mul_pow, ← mul_assoc, ← pow_add, hsplit]
    rw [e1]
    have h3 : (α * t) ^ Per.cost L ≤ ((α * t) ^ K3) ^ B.card * (α * t) ^ 2 := by
      rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ hαt hcostB
    have h4 : Real.exp (-(t / (2 * K1) * B.card)) =
        Real.exp (-(t / (2 * K1))) ^ B.card := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h4]
    have h5 : Real.exp (-(t / (2 * K1))) ^ B.card * (c2 ^ N * (α * t) ^ Per.cost L) ≤
        c2 ^ N * (α * t) ^ 2 * ((α * t) ^ K3 * Real.exp (-(t / (2 * K1)))) ^ B.card := by
      rw [mul_pow]
      have := mul_le_mul_of_nonneg_left h3
        (show 0 ≤ c2 ^ N * Real.exp (-(t / (2 * K1))) ^ B.card by positivity)
      exact (le_of_eq (by ring)).trans (this.trans (le_of_eq (by ring)))
    refine h5.trans ?_
    have h6 : ((α * t) ^ K3 * Real.exp (-(t / (2 * K1)))) ^ B.card ≤ 1 :=
      pow_le_one₀ (by positivity) hsmall
    exact mul_le_of_le_one_right (by positivity) h6
  -- cover
  have hcover : Set.univ.pi (fun _ : Fin N => repDom reps) ⊆
      (⋃ d : T, S d.1) ∪ {x | ¬ Function.Injective (lifted b1 b2 x)} := by
    intro x hx
    by_cases hxi : Function.Injective (lifted b1 b2 x)
    swap
    · exact Or.inr hxi
    refine Or.inl (Set.mem_iUnion.mpr ?_)
    have hxΛ : ∀ i, x i ∈ repDom reps := fun i => hx i (Set.mem_univ _)
    set c : Fin N → M := fun i => ⟨rc (x i), hM _ (hxΛ i)⟩ with hc
    set H := Finset.univ.filter fun i => IsHex δ (lifted b1 b2 x) (i, 0) with hH
    have hHm : ∀ i, i ∈ H ↔ IsHex δ (lifted b1 b2 x) (i, 0) := fun i => by simp [hH]
    have hlab : ∀ i, ∃ ν : Fin 6 → Fin N × (ℤ × ℤ),
        (i ∈ H → ∃ Q, HexData δ (lifted b1 b2 x) (i, 0) Q (fun p => ν (lab p))) ∧
        (i ∉ H → ν = fun _ => (i, 0)) := by
      intro i
      by_cases hi : i ∈ H
      · obtain ⟨Q, ν, h⟩ := (hHm i).mp hi
        refine ⟨fun k => ν (shellE k), fun _ => ⟨Q, h.congr fun p hp => ?_⟩,
          fun h' => absurd hi h'⟩
        change ν p = ν (shellE (lab p))
        rw [shellE_lab p hp]
      · exact ⟨fun _ => (i, 0), fun h => absurd h hi, fun _ => rfl⟩
    choose ν hν1 hν2 using hlab
    have hcell : ∀ (i : Fin N) (s : ℤ × ℤ),
        rc (lifted b1 b2 x (i, s)) = rc (x i) + (2 : ℤ) • τs s := fun i s => rc_add_ev _ _
    have hcinj : ∀ i ∈ H, ∀ j ∈ H, ∀ s, (c i).1 = (c j).1 + (2 : ℤ) • τs s → i = j ∧ s = 0 := by
      intro i hi j hj s e
      have h1 : rc (x i) = rc (lifted b1 b2 x (j, s)) := by rw [hcell]; exact e
      have h2 := norm_sq_lt_of_rc h1
      by_contra hne
      obtain ⟨Q, hQ⟩ := hν1 i hi
      have hne' : (j, s) ≠ (i, (0 : ℤ × ℤ)) := fun c' =>
        hne ⟨(Prod.mk.inj c').1.symm, (Prod.mk.inj c').2⟩
      have h3 := hQ.dist_lower hδ1 hne'
      rw [lifted_zero, norm_sub_rev] at h3
      have h4 := mul_le_mul_of_nonneg_right hδ1 ha.le
      have h5 := pow_le_pow_left₀ (show 0 ≤ 19 / 20 * aLJ by positivity)
        (show 19 / 20 * aLJ ≤ ‖x i - lifted b1 b2 x (j, s)‖ by linarith) 2
      nlinarith
    have hmem : (⟨(c, H), ν⟩ :
        Σ _ : (Fin N → M) × Finset (Fin N), Fin N → Fin 6 → Fin N × (ℤ × ℤ)) ∈ T := by
      rw [hT, Finset.mem_sigma]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcinj⟩, ?_⟩
      rw [hfib]
      refine Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun k => ?_
      dsimp only
      split
      swap
      · rename_i hi
        rw [hν2 i hi]; exact Finset.mem_singleton_self _
      rename_i hi
      obtain ⟨Q, hQ⟩ := hν1 i hi
      have hd := hQ.nbr_within hδ1 (shellE_mem k)
      simp only [lab_shellE] at hd
      rw [lifted_zero] at hd
      refine hcm c i (ν i k) ?_
      have e : (c (ν i k).1).1 + (2 : ℤ) • τs (ν i k).2 = rc (lifted b1 b2 x (ν i k)) :=
        (hcell _ _).symm
      rw [e]
      have h1 := rc_near hd
      have a1 := abs_le.mp h1.1
      have a2 := abs_le.mp h1.2
      change rc (lifted b1 b2 x (ν i k)) ∈ box (rc (x i))
      rw [hbox]
      simp only [Finset.mem_product, Finset.mem_Icc]
      omega
    exact ⟨⟨_, hmem⟩, hxi, hHm, hν1, fun i => rfl⟩
  -- conclusion
  have h1 : ∫⁻ x in Set.univ.pi (fun _ : Fin N => repDom reps),
      ENNReal.ofReal (Real.exp (-t * perExcess b1 b2 x)) ≤
      ∑ d ∈ T, ∫⁻ x in S d, ENNReal.ofReal (Real.exp (-t * perExcess b1 b2 x)) := by
    refine (lintegral_mono_set hcover).trans ((lintegral_union_le _ _ _).trans ?_)
    rw [setLIntegral_measure_zero _ _ (volume_not_incongruent hdet), add_zero]
    refine (lintegral_iUnion_le _ _).trans (le_of_eq ?_)
    rw [tsum_fintype]
    exact Finset.sum_coe_sort T
      (fun d => ∫⁻ x in S d, ENNReal.ofReal (Real.exp (-t * perExcess b1 b2 x)))
  refine h1.trans ((Finset.sum_le_sum hpiece).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
    (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_right hTcard (by positivity)).trans (le_of_eq ?_)
  rw [← mul_assoc, ← mul_pow]
  congr 2
  rw [hc2d, hγd]
  field_simp
  ring

end LJ.Local
