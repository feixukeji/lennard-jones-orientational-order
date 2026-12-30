import Order.ReferenceDerivative
import Order.MeanSlope
import Order.LawTransfer

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

theorem common_derivative (w : Window) :
    ∀ᶠ a in table w, ∀ r : Run, r.a = a → a.Valid → a.normBudget ≤ 1 →
      ∀ j, r.Input j → ∀ l ∈ interval a.w, ∀ L ≥ 4, ∀ k : ℕ, ∀ {e C : ℝ},
      Mod.Valid a (r.U j) l e C L →
      let top := a.topBit j
      let ν := Mod.measure (regularBase a (r.U j) top l k (M := L)) (startMass L)
      (∀ i : Vib.Sites L, Integrable (fun z => rootSlope a (r.U j) l L (torusPatch i z)) ν) →
      ∀ i : Vib.Sites L,
        (∫ z, rootSlope a (r.U j) l L (torusPatch i z) ∂ν) =
          deriv (site a (r.zeroBit j)) l - (Mod.model a L (r.zeroBit j) top k l).slope / sites L := by
  filter_upwards [Mod.mean_slope w, reference_derivative w] with a mean diff
  intro r eq val small j inp l hl L hL k e C valid top ν int i
  have reg := (graph_input (r := r) (by rwa [eq]) inp).1
  rw [eq] at reg
  have lp : 0 < L := by omega
  have ht : 0 < startMass L := by unfold startMass; positivity
  have ne : sites L ≠ 0 := by unfold sites; positivity
  have card : (Fintype.card (Vib.Sites L) : ℝ) = sites L := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, sites, pow_two]
  have same (s : Vib.Sites L) :
      (∫ z, rootSlope a (r.U j) l L (torusPatch s z) ∂ν) =
        ∫ z, rootSlope a (r.U j) l L (torusPatch i z) ∂ν :=
    Mod.mean_translation valid ht top k s i (rootSlope a (r.U j) l L)
  rw [(mean r eq val small j inp l hl L hL k).2, sub_sub_cancel]
  simp_rw [diff l hl reg lp]
  change _ = (∫ z, (∑ s, rootSlope a (r.U j) l L (torusPatch s z)) ∂ν) / sites L
  rw [integral_finsetSum _ (fun s _ => int s), sum_congr rfl (fun s _ => same s),
    sum_const, card_univ, nsmul_eq_mul, card, mul_div_cancel_left₀ _ ne]

end Orient.Vib.Pinned.Net
