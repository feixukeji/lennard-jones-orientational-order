import Order.GraphRelative
import Order.EndCharge

/-! Control the tails of the graph pair forces. For fixed offset the
map of directed spokes to their endpoints is a permutation, whether
or not the endpoint lies in the same component of the free set. -/
noncomputable section
open LJ LJ.Local Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q c C t B : ℝ}
    {G : Net b p y l q} {m : ℕ} {I : Finset (TestIndex b m)} {a : Params} {n : ℕ}
    {F : b.Space → ℝ}

lemma ends_budget (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (mar : Margin a l)
    (i : Fin b.free) {v : Lattice} (hv : v ≠ 0) (hb : 0 < B)
    (hess : ∀ x d, |Mod.D₂ (pair a (triPoint l v)) x d d| ≤ B/‖pt v‖^8*‖d‖^2) :
    ∃ g, Budget (probability (P.energy t)) g (96*B^2/c / ‖pt v‖^14) ∧
      ∀ z, 0 ≤ g z ∧ ∀ J w, singleSite i w → ‖w‖ ≤ 1 → (G.rootDrive a J v z w)^2 ≤ g z := by
  have total := Budget.sum (s := G.ends i v) fun s _ => relative_budget bound hc hC P ht s v
  have pos : 0 < ‖pt v‖ := zero_lt_one.trans_le (Mod.tri_le hv 1)
  refine ⟨_,(total.mul (sq_nonneg (B/‖pt v‖^8))).mono ?_,fun z =>
    ⟨mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _),
      fun J w => G.end_charge mar hv hb hess J z w i⟩⟩
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (G.ends_card i v) (by positivity)) (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

theorem graph_long_pairs (w : Window) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period}
      {y : b.Space} {q C t : ℝ} {G : Net b p y l q} {m n : ℕ} {I : Finset (TestIndex b m)}
      {F : b.Space → ℝ}, G.bounds false c C F → 0 < C →
      ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ i : Fin b.free, ∀ r, 0 < r → ∀ S : Finset Lattice, (∀ v ∈ S, r ≤ ‖pt v‖) →
      ∃ g, Budget (probability (P.energy t)) g (K/r^6) ∧
        ∀ z, ∀ J : Lattice → Finset G.Sites, ∀ u, singleSite i u → ‖u‖ ≤ 1 →
          (∑ v ∈ S, G.rootDrive a (J v) v z u)^2 ≤ g z := by
  obtain ⟨B,hB,pair⟩ := Mod.pair_decay w
  obtain ⟨D,hD,h⟩ := Mod.lattice_fourth
  let A := 96*B^2/c
  have ha : 0 < A := by unfold A; positivity
  refine ⟨D*(A*D),by positivity,?_⟩
  filter_upwards [pair,domains w] with a estimate dom
  intro l hl b p y q C t G m n I F bound hC P ht i r hr S large
  have nz (v) (hv : v ∈ S) : v ≠ 0 := by
    intro e
    have good := hr.trans_le (large _ hv)
    rw [e,pt,triPoint_zero,norm_zero] at good
    exact lt_irrefl _ good
  have fourth := h S (fun hz => nz 0 hz rfl)
  choose! g pay major using fun v hv =>
    ends_budget bound hc hC P ht (dom.margin _ hl) i (nz v hv) hB (estimate _ hl v (nz v hv))
  have bill := Budget.sum (s := S) (F := fun v z => ‖pt v‖^4*g v z)
    (A := fun v => ‖pt v‖^4*(A / ‖pt v‖^14)) (fun v hv => (pay v hv).mul (by positivity))
  refine ⟨_,(bill.mul hD.le).mono ?_,?_⟩
  · rw [mul_div_assoc,mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hD.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right fourth (pow_nonneg hr.le 6)) ha.le)
    rw [sum_div,mul_sum]
    refine sum_le_sum fun v hv => ?_
    have vp := hr.trans_le (large v hv)
    calc
      _ = A*((‖pt v‖^4)⁻¹/‖pt v‖^6) := by field_simp
      _ ≤ _ := by gcongr; exact large v hv
  intro z J u single unit
  have nn (v) (hv : v ∈ S) : 0 ≤ ‖pt v‖^4*g v z := mul_nonneg (by positivity) (major v hv z).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right fourth (sum_nonneg nn))
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun v _ => by positivity) nn ?_
  intro v hv
  have vp := hr.trans_le (large v hv)
  rw [inv_mul_cancel_left₀ (by positivity)]
  exact (major v hv z).2 (J v) u single unit

end Orient.Vib.Pinned.Net
