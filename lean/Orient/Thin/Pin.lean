import Orient.Thin.FieldTest

/-! Inserting a rejection into a fixed finite set. The selected rejection
is costly even if other rejected particles are present; their field is
retained as an explicit multiplicative test. -/
noncomputable section
open MeasureTheory Set Filter LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin

def OnTorus (p : Period) (X : Sites) := ∀ a ∈ X, a ∈ p.domain

structure Regime (w : Window) (p : Period) (β μ η M : ℝ) : Prop where
  hp : 4 < p.L
  hb : 1 ≤ β
  hμ : μ ≤ w.hi
  hη : 0 < η
  hs : η ≤ 1/2
  hM : 1 ≤ M
  strong : Repels {w with hi := w.hi+M, hi_ge := by linarith [w.hi_ge]} η
  tests : ∀ a, ∃ g, FieldTest w p β (M*β) a g

variable {w : Window} {p : Period} {β μ η M : ℝ} {X Y A : Sites} {a : Plane}

lemma regime_exists (w : Window) : ∃ η₀ M : ℝ, 0 < η₀ ∧
    ∀ {η : ℝ}, 0 < η → η ≤ η₀ → ∀ {β μ : ℝ}, 1 ≤ β → μ ≤ w.hi →
    ∀ {p : Period}, 4 < p.L → Regime w p β μ η M := by
  obtain ⟨M,hM,h⟩ := field_tests w
  let w' := {w with hi := w.hi+M,hi_ge := by linarith [w.hi_ge]}
  obtain ⟨t,ht,_,hr⟩ := repulsion w'
  refine ⟨min t (1/2),M,by positivity,fun {η} hη he {β μ} hb hμ {p} hp =>
    ⟨hp,hb,hμ,hη,(le_min_iff.mp he).2,hM,?_,h hp hb⟩⟩
  exact fun ht ht' => hr ht (ht'.trans (le_min_iff.mp he).1)

lemma OnTorus.mono (h : OnTorus p X) (hs : Y ⊆ X) : OnTorus p Y := fun _ hy => h _ (hs hy)
lemma OnTorus.union (h : OnTorus p X) (h' : OnTorus p Y) : OnTorus p (X ∪ Y) :=
  fun y hy => (Finset.mem_union.mp hy).elim (h y) (h' y)
lemma OnTorus.central (h : OnTorus p X) : p.central (conf X) = X :=
  inter_eq_left.mpr fun _ hx => h _ hx
lemma OnTorus.ins (h : OnTorus p X) (ha : a ∈ p.domain) : OnTorus p (insert a X) := by
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl|h'
  · exact ha
  exact h y h'

lemma action_conf (w : Window) (hp : 4 < p.L) (μ : ℝ) (hX : OnTorus p X)
    (hY : OnTorus p Y) (hd : Disjoint X Y) :
    p.action w.m w.n μ (conf (X ∪ Y)) = p.action w.m w.n μ (conf X) +
      p.action w.m w.n μ (conf Y) + p.interaction w.m w.n (conf X) (conf Y) := by
  rw [conf_union]
  apply action_join hp (by linarith [w.hn]) w.hm
  rw [hY.central,hX.central]
  exact Set.disjoint_left.mpr fun _ hy hx => Finset.disjoint_left.mp hd hx hy

lemma interaction_ins (w : Window) (hX : OnTorus p X) (ha : a ∈ p.domain)
    (h : a ∉ X) (Y : Sites) :
    p.interaction w.m w.n (conf (insert a X)) (conf Y) =
      wx w.m w.n (p.lift (conf Y)) a + p.interaction w.m w.n (conf X) (conf Y) := by
  rw [Period.interaction,central_sum,sites_conf (hX.ins ha),Finset.sum_insert h,
    Period.interaction,central_sum,sites_conf hX]

def siteCost (w : Window) (p : Period) (μ : ℝ) (X Y : Sites) :=
  p.action w.m w.n μ (conf (X ∪ Y)) - p.action w.m w.n μ (conf X)

def siteMass (w : Window) (p : Period) (β μ η : ℝ) (X Y : Sites) : ℝ≥0∞ :=
  ex (-β * siteCost w p μ X Y) * ENNReal.ofReal (priority η p X Y)

lemma integrand_conf (w : Window) (β μ η : ℝ) (hX : OnTorus p X) (hY : OnTorus p Y) :
    integrand w β μ η p (conf X) (conf Y) = siteMass w p β μ η X Y := by
  rw [integrand,← conf_union,p.weight_action,p.weight_action,← Real.exp_sub,
    score,sites_conf hX,sites_conf hY,ENNReal.ofReal_mul (Real.exp_pos _).le,siteMass,
    ex,siteCost,mul_sub]
  rfl

lemma siteMass_zero (w : Window) (p : Period) (β μ : ℝ) (hη : 0 < η)
    (h : ¬ Anchored η p X Y) : siteMass w p β μ η X Y = 0 := by
  have he : priority η p X Y = 0 := by
    by_contra hn
    exact h (reject_anchor hη _ rfl hn)
  rw [siteMass,he,ENNReal.ofReal_zero,mul_zero]

namespace Regime
variable (h : Regime w p β μ η M)
include h

lemma costly (hX : OnTorus p X) (hh : hard η p X ≠ 0) (hA : Admissible p X A)
    (ha : Anchored η p X A) (hne : A.Nonempty) :
    ∃ a ∈ A, siteCost w p μ X (A.erase a) + M + 2 ≤ siteCost w p μ X A := by
  have hm := hX.union (Y := A) hA.1
  obtain ⟨a,ha,z,hz,hne',t,ht,htη,hd,hs⟩ := closest h.hη hh ha hA.2 hne hm
  have hax := Finset.mem_union_right X ha
  have htL : t ≤ p.L := by linarith [h.hp,h.hs]
  have hsp := lift_spaced htL (conf (X ∪ A)) fun x hx y hy => hs x hx.1 y hy.1
  let w' := {w with hi := w.hi+M,hi_ge := by linarith [w.hi_ge,h.hM]}
  have hm' : μ+M ≤ w'.hi := add_le_add_left h.hμ _
  have hc := cost_one w' h.strong h.hp hm' ht htη hax hz hne' hm hsp hd
  have hx : a ∉ X := fun hx => Finset.disjoint_left.mp hA.2 hx ha
  have he : (X ∪ A).erase a = X ∪ A.erase a := by
    ext x; by_cases h : x = a <;> simp [h,hx]
  have hcard : (p.central (conf (X ∪ A))).ncard =
      (p.central (conf ((X ∪ A).erase a))).ncard + 1 := by
    rw [hm.central,(hm.mono (Finset.erase_subset _ _)).central]
    simpa only [Set.ncard_coe_finset] using (Finset.card_erase_add_one hax).symm
  rw [he] at hc hcard
  refine ⟨a,ha,?_⟩
  unfold siteCost Period.action
  unfold Period.action at hc
  rw [hcard,Nat.cast_add,Nat.cast_one] at hc ⊢
  dsimp only [w'] at hc
  linarith

lemma cost_all (hX : OnTorus p X) (hh : hard η p X ≠ 0) (hY : Admissible p X Y)
    (ha : Anchored η p X Y) : M * Y.card ≤ siteCost w p μ X Y := by
  induction Y using Finset.strongInductionOn with
  | _ Z ih =>
    rcases Z.eq_empty_or_nonempty with rfl|hne
    · simp [siteCost]
    obtain ⟨a,ha',he⟩ := h.costly hX hh hY ha hne
    have h1 := ih (Z.erase a) (Finset.erase_ssubset ha')
      ⟨fun _ hz => hY.1 _ (Finset.mem_erase.mp hz).2,hY.2.mono_right (Finset.erase_subset _ _)⟩
      (fun z hz => ha z (Finset.mem_erase.mp hz).2)
    have hc : ((Z.erase a).card : ℝ)+1 = Z.card := by exact_mod_cast Finset.card_erase_add_one ha'
    rw [← hc]
    linarith

lemma initial (hX : OnTorus p X) (hh : hard η p X ≠ 0) (hY : Admissible p X Y) :
    siteMass w p β μ η X Y ≤ ex (-(M*β) * Y.card) := by
  by_cases ha : Anchored η p X Y
  · refine (mul_le_of_le_one_right zero_le (show ENNReal.ofReal (priority η p X Y) ≤ 1 by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (priority_bounds _ _ _ _).2)).trans (ex_mono ?_)
    linarith [mul_le_mul_of_nonneg_left (h.cost_all hX hh hY ha) (by linarith [h.hb] : 0 ≤ β)]
  rw [siteMass_zero w p β μ h.hη ha]
  exact zero_le

end Regime
end Orient.Thin
