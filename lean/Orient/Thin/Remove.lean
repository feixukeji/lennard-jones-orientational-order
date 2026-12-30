import Orient.Thin.Pin

/-! Uniform exponential moments and factorial densities for the gas of
rejections above any fixed separated configuration. -/
noncomputable section
open MeasureTheory Set Filter LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin
variable {w : Window} {p : Period} {β μ η M : ℝ} {X Y A : Sites} {a : Plane}

lemma siteCost_step (w : Window) (hp : 4 < p.L) (μ : ℝ)
    (hX : OnTorus p X) (hA : Admissible p X A) (ha : a ∈ A)
    (hY : Admissible p X Y) (hd : Disjoint A Y) :
    siteCost w p μ X (A ∪ Y) - siteCost w p μ X (A.erase a ∪ Y) =
      siteCost w p μ X A - siteCost w p μ X (A.erase a) +
        wx w.m w.n (p.lift (conf Y)) a := by
  let Z := X ∪ A.erase a
  have hm : OnTorus p Z := hX.union (fun y hy => hA.1 y (Finset.mem_erase.mp hy).2)
  have hn : a ∉ Z := by
    simp [Z,show a ∉ X from fun h => Finset.disjoint_left.mp hA.2 h ha]
  have he : insert a Z = X ∪ A := by
    unfold Z
    ext y
    by_cases h : y = a <;> simp [h,ha]
  have h1 := interaction_ins w hm (hA.1 _ ha) hn Y
  rw [he] at h1
  unfold siteCost
  rw [← Finset.union_assoc,← Finset.union_assoc X (A.erase a),
    action_conf w hp μ (hX.union (Y := A) hA.1) hY.1
      (Finset.disjoint_union_left.mpr ⟨hY.2,hd⟩),
    action_conf w hp μ hm hY.1
      (Finset.disjoint_union_left.mpr ⟨hY.2,hd.mono_left (Finset.erase_subset _ _)⟩)]
  unfold Z at *
  linarith

namespace Regime
variable (h : Regime w p β μ η M)
include h

lemma site_step (hX : OnTorus p X) (hA : Admissible p X A) (ha : a ∈ A)
    (hY : Admissible p X Y) (hd : Disjoint A Y) {g : Plane → ℝ}
    (hg : FieldTest w p β (M*β) a g)
    (hc : siteCost w p μ X (A.erase a) + M + 2 ≤ siteCost w p μ X A) :
    siteMass w p β μ η X (A ∪ Y) ≤ ex (-(M*β)-2) *
      (mult p (fun y => 1 + g y) (conf Y) * siteMass w p β μ η X (A.erase a ∪ Y)) := by
  have he := siteCost_step w h.hp μ hX hA ha hY hd
  have haY : a ∉ Y := Finset.disjoint_left.mp hd ha
  have hq : priority η p X (A ∪ Y) ≤ priority η p X (A.erase a ∪ Y) := by
    have heq : A ∪ Y = insert a (A.erase a ∪ Y) := by
      ext y; by_cases h : y = a <;> simp [h,ha]
    rw [heq]
    exact priority_extra η p X (by simp [haY])
  have h1 : -β * siteCost w p μ X (A ∪ Y) ≤
      -(M*β)-2 + (-β * wx w.m w.n (p.lift (conf Y)) a +
        -β * siteCost w p μ X (A.erase a ∪ Y)) := by
    have h0 : 0 ≤ β := by linarith [h.hb]
    linarith [mul_le_mul_of_nonneg_left hc h0,congrArg (β * ·) he,h.hb]
  unfold siteMass
  refine (mul_le_mul' (ex_mono h1) (ENNReal.ofReal_le_ofReal hq)).trans ?_
  rw [ex_add,ex_add,mul_assoc,mul_assoc]
  exact mul_le_mul_right (mul_le_mul_left (hg.mult_field h.hp _) _) _

lemma removal (hX : OnTorus p X) (hh : hard η p X ≠ 0) :
    Removal p X (integrand w β μ η p (conf X)) (M*β) := by
  intro A hA hne
  have key : ∃ a ∈ A, Anchored η p X A →
      siteCost w p μ X (A.erase a) + M + 2 ≤ siteCost w p μ X A := by
    by_cases he : Anchored η p X A
    · obtain ⟨a,ha,hc⟩ := h.costly hX hh hA he hne
      exact ⟨a,ha,fun _ => hc⟩
    · obtain ⟨a,ha⟩ := hne
      exact ⟨a,ha,fun h => (he h).elim⟩
  obtain ⟨a,ha,hc⟩ := key
  obtain ⟨g,hg⟩ := h.tests a
  refine ⟨a,ha,g,hg.toTest,hg.budget.trans (Real.exp_le_one_iff.mpr (by linarith [h.hb])),?_⟩
  filter_upwards [hA.ae hX] with T hT
  let Y := sites p T
  have hY : Admissible p X Y :=
    ⟨fun _ hy => (mem_sites.mp hy).2,(Finset.disjoint_union_right.mp hT.2.1.2).2⟩
  have e : conf Y = T := conf_sites hT.1
  have e' : OnTorus p (A.erase a ∪ Y) :=
    OnTorus.union (fun _ hy => hA.1 _ (Finset.mem_erase.mp hy).2) hY.1
  have e1 := integrand_conf w β μ η hX (Y := A ∪ Y) hT.2.1.1
  have e2 := integrand_conf w β μ η hX e'
  rw [conf_union,e] at e1 e2
  rw [e1,e2]
  by_cases he : Anchored η p X A
  · simpa only [e] using h.site_step hX hA ha hY hT.2.2 hg (hc he)
  · rw [siteMass_zero w p β μ h.hη (show ¬Anchored η p X (A ∪ Y) from
      fun h' => he fun y hy => h' y (Finset.mem_union_left _ hy))]
    exact zero_le

theorem rho (hX : OnTorus p X) (hh : hard η p X ≠ 0) :
    RhoBound p X (integrand w β μ η p (conf X)) (M*β) 0 := by
  refine ruelle (integrand_meas _ _ _ _ _ _) hX (h.removal hX hh)
    (part_ge_one _ _ _ _ _ _) ?_
  intro S hs hd
  have hY : OnTorus p (sites p S) := fun _ hy => (mem_sites.mp hy).2
  have he := integrand_conf w β μ η hX hY
  rw [conf_sites hs] at he
  rw [he]
  exact h.initial hX hh ⟨hY,hd⟩

theorem field_moment (hX : OnTorus p X) (hh : hard η p X ≠ 0) {g : Plane → ℝ}
    (hg : FieldTest w p β (M*β) a g) :
    (∫⁻ T, mult p (fun y => 1+g y) T * integrand w β μ η p (conf X) T ∂mQ p.domain) ≤
      ex (Real.exp (-β)) * part w β μ η p (conf X) := by
  have he : Admissible p X ∅ := by simp [Admissible]
  have hh' := (h.rho hX hh).multiple (integrand_meas _ _ _ _ _ _) hX he hg.toTest
  simp only [show conf ∅ = emp by apply Config.ext'; simp [conf,emp],
    emp_jn, Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero,zero_add] at hh'
  exact hh'.trans (mul_le_mul_left (ex_mono hg.budget) _)

end Regime
end Orient.Thin
