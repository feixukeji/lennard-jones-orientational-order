import Order.ForcePatch
import Order.GraphLongPair
import Order.GraphBoxes

noncomputable section
open LJ Finset Real Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q c C t H A r : ℝ}
    {G : Net b p y l q} {m n M N : ℕ} {I : Finset (TestIndex b m)}
    {a : Params} {U : Correction} {F : b.Space → ℝ}
    {D : Finset Lattice} {s : G.Sites} {f : Lattice → Fin N}
    {E : Vec (N*2) →ₗᵢ[ℝ] InputVec b}

def longItems (G : Net b p y l q) (a : Params) (U : Correction) (J : Finset ℕ)
    (z v : InputVec b) :=
  ∑ k ∈ J, G.itemDrive a U k (G.core (listRadius a) k) z v

theorem graph_long_lists (w : Window) (hc : 0 < c) :
    ∃ K : ℝ → ℝ, (∀ A ≥ 1, 0 < K A) ∧ ∀ᶠ a in table w, ∀ A ≥ 1, ∀ U H, Regular a.η H U →
      PlaneNorm a.η U a.normBudget → 0 ≤ a.normBudget →
      ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space} {C t : ℝ}
      {G : Net b p y l a.analytic} {m n : ℕ} {I : Finset (TestIndex b m)} {F : b.Space → ℝ},
      G.bounds false c C F → 0 < C → ∀ P : MassPath (G.lattice F a n I), 0 < t →
      (b.placed p y).card = b.fixed+b.free → b.K.Nonempty →
      b.K = univ.image (fun j => p.wrap (b.pin j)) →
      ∀ {M N : ℕ} {D : Finset Lattice} {s : G.Sites} {f : Lattice → Fin N}
      {E : Vec (N*2) →ₗᵢ[ℝ] InputVec b}, 0 < M → G.distance s ≤ A*M →
      G.openAt s M → D ⊆ ball M → G.Reads D s f E →
      ∀ r, 0 < r → ∀ J : Finset ℕ, (∀ k ∈ J, r ≤ (2:ℝ)^k) →
      ∃ g, Budget (probability (P.energy t)) g (K A*M^2/(r^5*√r)) ∧
        ∀ z, normSq (fun i => G.longItems a U J z (E (Block.coord D f i))) ≤ g z := by
  obtain ⟨K,hK,series⟩ := vector_series
  have rad : 5 ≤ Mod.radius w := by
    have h : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
    have l := Exp.ell_pos (hn w) w.hm (zero_lt_one.trans h)
    unfold Mod.radius
    linarith only [show 0 < 10 / Exp.ell w.m w.n (right w) by positivity]
  refine ⟨fun A => K*seriesPrice c A (Mod.radius w),
    fun A ha => mul_pos hK (seriesPrice_pos ha hc rad),?_⟩
  filter_upwards [Mod.force_table w (by norm_num : (4:ℝ)/63 ≤ 1/15),domains w,
    analytic_range w,tight_range w,Block.trace_table w 0 0] with a estimate dom lim tc par
  intro A ha U H reg norm hn l mem b p y C t G m n I F bound hC P ht card pin fixed M N D s f E
    hm upper openP sub read r hr J size
  have price := seriesPrice_pos ha hc rad
  have mar := dom.margin l mem
  have hl : 0 < l := by linarith only [mar.gap,mar.eta]
  have eq := par.2.2.1
  rw [← eq] at rad price ⊢
  choose R pay major using fun k => force_patch bound hc hC P ht mar reg hl lim.1 tc card pin
    fixed ha rad hm upper openP sub read k (estimate U H reg norm hn l mar k)
  obtain ⟨g,fee,h⟩ := series (d := D.card*2) (by positivity :
    0 ≤ seriesPrice c A (listRadius a)*M^2) hr J size R (fun k _ => pay k)
  rw [← mul_assoc K] at fee
  exact ⟨g,fee,fun z => h z (fun k i => G.itemDrive a U k (G.core (listRadius a) k)
    z (E (Block.coord D f i))) (fun k _ => major k z)⟩

end Orient.Vib.Pinned.Net
