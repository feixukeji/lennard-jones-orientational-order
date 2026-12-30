import Order.RawShell

/-! The physical correction on each deep layer is the difference of
the actual rank contributions plus a continuous linear function. -/
noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y x : b.Space} {l q L t : ℝ} {a : Params}
  {U : Correction} {v : b.Label → b.Label → Lattice} (G : Net b p y l q)

def linearLayer (a : Params) (U : Correction) (k : ℕ) : b.Space →L[ℝ] ℝ :=
  ∑ s ∈ G.core (listRadius a) k, fderiv ℝ (G.raw a U k s) 0

def linearLists (a : Params) (U : Correction) (n : ℕ) : b.Space →L[ℝ] ℝ :=
  (6:ℝ)⁻¹ • ∑ k ∈ range n, G.linearLayer a U k

lemma core_sum {B : ℝ} {k : ℕ} (F : G.Sites → ℝ) (P : Fin b.free → ℝ)
    (e : ∀ i ∈ interiorSites p b y B l k, ∀ j, F (G.ext.map i,j) = P i) :
    (∑ s ∈ G.core B k, F s) = 6*∑ i ∈ interiorSites p b y B l k, P i := by
  rw [core,sum_product,sum_image G.ext.map.injective.injOn,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [e i hi,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]

theorem true_lists (hl : 0 < l) (mar : Margin a (l/2)) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (good : ∀ i, Good l q (lifted b p y) (p.wrap (y i))) (hq : q ≤ 1/100)
    (hb : 5 ≤ listRadius a) (size : 5 ≤ listRadius a*l)
    (choice : Root.LiftChoice p b y v t) (hr : 8*t ≤ p.L) (reg : Regular a.η L U)
    (card : (b.placed p y).card = b.fixed+b.free) (sy : separated p a.η (b.placed p y))
    (rel : b.rel p a.pairTol y x) (sep : separated p a.η (b.placed p x))
    (cx : (b.placed p x).card = b.fixed+b.free)
    {n : ℕ} (le : 2^n ≤ t) :
    let A := listDepth (listRadius a) l
    G.lists true a U (n+1) (√a.β • (x-y)) =
      (∑ k ∈ range (n+1), Root.deepShell p U b y y v A k) + G.linearLists a U (n+1) (x-y) -
      (∑ k ∈ range (n+1), Root.deepShell p U b x y v A k) := by
  intro A
  have layerEq (k : ℕ) (hk : k ∈ range (n+1)) :
      G.layer true a U k (√a.β • (x-y)) - G.linearLayer a U k (x-y) =
      6*(Root.deepShell p U b y y v A k - Root.deepShell p U b x y v A k) := by
    have scale := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.le_of_lt_succ (mem_range.mp hk))).trans le
    unfold layer linearLayer Root.deepShell
    rw [_root_.sum_apply,← sum_sub_distrib,← sum_sub_distrib]
    refine G.core_sum (k := k) (B := listRadius a) _ _ (fun i hi j => ?_)
    rw [G.true_item hl mar tc fixed good hq hb size choice hr reg card sy rel sep cx scale hi j]
    ring
  have total := sum_congr rfl layerEq
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib] at total
  rw [lists,linearLists,smul_apply,smul_eq_mul,_root_.sum_apply]
  linarith only [total]

end Orient.Vib.Pinned.Net
