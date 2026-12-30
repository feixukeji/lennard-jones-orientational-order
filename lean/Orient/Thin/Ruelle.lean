import Orient.Thin.Activity

/-! A factorial density estimate by iteration. Each step removes a pinned
point. Expanding its interaction with the unpinned points produces new pins;
`mult_integral` sums their cost. The initial area loss disappears in finitely
many iterations, with no thermodynamic limit in the argument. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin

def ex (x : ℝ) := ENNReal.ofReal (Real.exp x)
lemma ex_add (x y : ℝ) : ex (x+y) = ex x * ex y := by
  rw [ex,ex,ex,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
lemma ex_mono {x y : ℝ} (h : x ≤ y) : ex x ≤ ex y :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)
@[simp] lemma ex_zero : ex 0 = 1 := by simp [ex]

def Admissible (p : Period) (X A : Sites) :=
  (∀ y ∈ A, y ∈ p.domain) ∧ Disjoint X A

def RhoBound (p : Period) (X : Sites) (F : Config → ℝ≥0∞) (b L : ℝ) :=
  ∀ A, Admissible p X A →
    pinned p F (conf A) ≤ ex (L - b*A.card) * ∫⁻ T, F T ∂mQ p.domain

variable {p : Period} {X A : Sites} {F : Config → ℝ≥0∞} {b L : ℝ}

lemma Admissible.ae (hX : ∀ x ∈ X, x ∈ p.domain) (ha : Admissible p X A) :
    ∀ᵐ T ∂mQ p.domain, T.val ⊆ p.domain ∧
      Admissible p X (A ∪ sites p T) ∧ Disjoint A (sites p T) := by
  filter_upwards [ae_inside p,ae_sites_disjoint p (conf X),ae_sites_disjoint p (conf A)] with T h h1 h2
  rw [sites_conf hX] at h1
  rw [sites_conf ha.1] at h2
  refine ⟨h,⟨?_,Finset.disjoint_union_right.mpr ⟨ha.2,h1.symm⟩⟩,h2.symm⟩
  intro y hy
  rcases Finset.mem_union.mp hy with h|h
  · exact ha.1 _ h
  · exact (mem_sites.mp h).2

structure Test (p : Period) (g : Plane → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ y, 0 ≤ g y
  int : IntegrableOn g p.domain

lemma mult_scale (p : Period) (b : ℝ) {g : Plane → ℝ} (_hg : Test p g) (S : Config) :
    mult p (fun x => Real.exp (-b) * g x) S =
      ex (-b * (sites p S).card) * mult p g S := by
  rw [mult,mult,Finset.prod_mul_distrib,Finset.prod_const,
    ← Real.exp_nat_mul, mul_comm ((sites p S).card : ℝ),
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

lemma RhoBound.multiple (h : RhoBound p X F b L) (hm : Measurable F)
    (hX : ∀ x ∈ X, x ∈ p.domain) (ha : Admissible p X A)
    {g : Plane → ℝ} (hg : Test p g) :
    (∫⁻ T, mult p (fun x => 1+g x) T * F (jn (conf A) T) ∂mQ p.domain) ≤
      ex (L - b*A.card + Real.exp (-b) * ∫ y in p.domain, g y) *
        ∫⁻ T, F T ∂mQ p.domain := by
  let Z := ∫⁻ T, F T ∂mQ p.domain
  let G := fun T => F (jn (conf A) T)
  let u := fun x => Real.exp (-b) * g x
  have hu : Test p u := ⟨hg.meas.const_mul _,fun x => mul_nonneg (Real.exp_pos _).le (hg.nonneg x),
    hg.int.const_mul _⟩
  have hG : Measurable G := hm.comp (measurable_jn' _)
  rw [expand_mult p hG hg.meas hg.nonneg]
  calc
    _ ≤ ∫⁻ S, mult p u S * (ex (L-b*A.card) * Z) ∂mQ p.domain := by
      refine lintegral_mono_ae ?_
      filter_upwards [ha.ae hX] with S hS
      have e : pinned p G S = pinned p F (conf (A ∪ sites p S)) := by
        rw [conf_union,conf_sites hS.1]
        simp only [pinned,G,jn_assoc]
      rw [e,mult_scale p b hg]
      refine (mul_le_mul_right (h _ hS.2.1) _).trans ?_
      rw [Finset.card_union_of_disjoint hS.2.2,Nat.cast_add,
        show L-b*(A.card+(sites p S).card) = -b*(sites p S).card + (L-b*A.card) by ring,ex_add]
      unfold Z
      exact le_of_eq (by ac_rfl)
    _ = _ := by
      rw [lintegral_mul_const _ (mult_meas p hu.meas hu.nonneg),
        mult_integral p hu.meas hu.nonneg hu.int,ex_add]
      unfold u
      rw [integral_const_mul,← mul_assoc,mul_comm (ENNReal.ofReal _)]
      rfl

def Removal (p : Period) (X : Sites) (F : Config → ℝ≥0∞) (b : ℝ) :=
  ∀ A, Admissible p X A → A.Nonempty →
    ∃ a ∈ A, ∃ g : Plane → ℝ, Test p g ∧ Real.exp (-b) * (∫ y in p.domain, g y) ≤ 1 ∧
      ∀ᵐ T ∂mQ p.domain, F (jn (conf A) T) ≤ ex (-b-2) *
        (mult p (fun y => 1+g y) T * F (jn (conf (A.erase a)) T))

lemma RhoBound.improve (h : RhoBound p X F b (L+1)) (hL : 0 ≤ L) (hm : Measurable F)
    (hX : ∀ x ∈ X, x ∈ p.domain) (hr : Removal p X F b) : RhoBound p X F b L := by
  intro A hA
  rcases A.eq_empty_or_nonempty with e|ha
  · have e' : conf ∅ = emp := Config.ext' (by simp [conf,emp])
    rw [e,e',pinned,Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero]
    simp only [emp_jn]
    exact le_mul_of_one_le_left zero_le (by simpa only [ex_zero] using ex_mono hL)
  obtain ⟨a,ha,g,hg,hb,hstep⟩ := hr A hA ha
  have he : Admissible p X (A.erase a) :=
    ⟨fun _ h => hA.1 _ (Finset.mem_erase.mp h).2,hA.2.mono_right (Finset.erase_subset _ _)⟩
  refine (lintegral_mono_ae hstep).trans ?_
  rw [lintegral_const_mul' _ _ (show ex (-b-2) ≠ ⊤ from ENNReal.ofReal_ne_top)]
  refine (mul_le_mul_right (h.multiple hm hX he hg) _).trans ?_
  rw [← mul_assoc,← ex_add]
  refine mul_le_mul_left (ex_mono ?_) _
  have hc : ((A.erase a).card : ℝ) + 1 = A.card := by exact_mod_cast Finset.card_erase_add_one ha
  rw [← hc]
  linarith

theorem ruelle (hm : Measurable F) (hX : ∀ x ∈ X, x ∈ p.domain) (hr : Removal p X F b)
    (hz : 1 ≤ ∫⁻ S, F S ∂mQ p.domain)
    (h0 : ∀ S, S.val ⊆ p.domain → Disjoint X (sites p S) →
      F S ≤ ex (-b * (sites p S).card)) : RhoBound p X F b 0 := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((volume p.domain).toReal * Real.exp (-b))
  have h : RhoBound p X F b (N : ℝ) := by
    intro A ha
    refine le_trans (b := ∫⁻ T, ex (-b*A.card) * tilt (-b) p T ∂mQ p.domain)
      (lintegral_mono_ae ?_) ?_
    · filter_upwards [ha.ae hX] with T hT
      have hD : (jn (conf A) T).val ⊆ p.domain := union_subset hT.1 (fun _ h => ha.1 _ h)
      have he : sites p (jn (conf A) T) = A ∪ sites p T := by rw [sites_join,sites_conf ha.1]
      refine (h0 _ hD (he.symm ▸ hT.2.1.2)).trans ?_
      rw [he,Finset.card_union_of_disjoint hT.2.2,Nat.cast_add,mul_add,ex_add,
        mul_comm (-b) ((sites p T).card : ℝ)]
      exact le_rfl
    · rw [lintegral_const_mul _ (tilt_meas _ _),tilt_integral]
      change ex _ * ex _ ≤ _
      rw [← ex_add]
      exact (ex_mono (by linarith : -b*A.card + (volume p.domain).toReal * Real.exp (-b)
        ≤ N-b*A.card)).trans (le_mul_of_one_le_right zero_le hz)
  clear hN
  induction N with
  | zero => simpa using h
  | succ N ih =>
    rw [Nat.cast_succ] at h
    exact ih (h.improve (by positivity) hm hX hr)

end Orient.Thin
