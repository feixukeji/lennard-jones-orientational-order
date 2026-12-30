import Order.GraphRead
import Order.BoxPrice

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Block Cpl FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} {G : Net b p y l q}
    {s : G.Sites} {N d k : ℕ} {f : Lattice → Fin N} {A : Vec (N*2) →ₗᵢ[ℝ] InputVec b}
    {K : InputVec b → ℝ} {t : ℝ}

lemma Reads.mono {D S : Finset Lattice} (h : G.Reads D s f A) (sub : S ⊆ D) :
    G.Reads S s f A := fun w v hv => h w v (sub hv)

lemma read_forms (hl : 0 < l) {r : ℕ} (hr : 0 < r)
    (fit : 2*r ≤ d) (openP : G.openAt s d) (read : G.Reads (Block.square r) s f A)
    (w : InputVec b) :
    let X := Block.field f (evaluate A w)
    Swap.Str.mass₂ (Block.square r) X ≤ ‖w‖^2 ∧
    Swap.Str.gradient (Block.square r) X ≤ 6*(2*G.gradient false ((flatten b).symm w)) := by
  intro X
  let u := (flatten b).symm w
  let Y := G.readPatch s u
  obtain ⟨J,_,mass⟩ := G.patch_labels hl hr fit openP
  have h (v) (hv : v ∈ Block.square r) : X v = Y v := read w v hv
  constructor
  · rw [← unflatten_mass]
    refine le_trans (le_of_eq (Eq.trans ?_ (mass u))) ?_
    · exact sum_congr rfl fun i hi => by rw [h i hi]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun _ _ _ => sq_nonneg _)
  rw [← mul_assoc,show (6:ℝ)*2 = 12 by norm_num]
  refine le_trans (le_of_eq ?_) (G.read_gradient openP _ (square_in_ball fit) u)
  refine sum_congr rfl fun e he => ?_
  obtain ⟨a,b⟩ := mem_filter.mp he
  rw [h _ b,h _ (mem_product.mp a).1]

lemma read_gap (P : MassPath K) (pt : 0 < t) (u : ℝ)
    (read : G.Reads (Block.square (16^k)) s f A) :
    G.tileValue (G.traceGap (probability (P.energy t)) u) k s =
      bandTrace (16^(k+1)) f (P.chart pt A) - u := by
  rw [trace_read,scale_exact,Nat.cast_pow,Nat.cast_ofNat,tileValue]
  simp only [traceGap,sum_sub_distrib,sum_const,Block.square_card,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,sub_div,mul_div_cancel_left₀ _ (by positivity :
      ((16:ℝ)^k)^2 ≠ 0)]
  congr 2
  refine sum_congr rfl fun v hv => ?_
  exact integral_congr_ae (.of_forall fun w => by
    change _ = ‖Block.field f (evaluate A w) v‖^2
    rw [read w v hv]
    rfl)

lemma graph_bands (hl : 0 < l) {r : ℕ} (hr : 16 ≤ r)
    (fit : 2*patchSize r ≤ d) (openP : G.openAt s d)
    (read : G.Reads (Block.square (patchSize r)) s f A)
    (P : MassPath K) (pt : 0 < t)
    {c B : ℝ} (hc : 0 < c) (hb : traceFactor (c/2) ≤ B)
    (form : ∀ z w, c*G.gradient false ((flatten b).symm w) + 2*t*‖w‖^2 ≤
      Mod.D₂ (P.energy t) z w w)
    {j : ℕ} (hj : j ≤ rootLevel r) (needed : j ≠ 0 ∨ 1 ≤ √(2*t)*r) :
    (levels r f j).Dual (P.chart pt A) (B*variance (2^j) (Cpl.factor r (√(2*t)))) := by
  refine local_dual hr pt (half_pos hc) hb f (P.chart pt A)
    (fun w => 2*G.gradient false ((flatten b).symm w))
    (fun _ => mul_nonneg (by norm_num) (G.gradient_nn _ _)) ?_
    (read_forms (G := G) (s := s) (f := f) (A := A) hl (size_pos r) fit openP read) hj needed
  intro z w
  rw [← mul_assoc (c/2) 2,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact form z w

end Orient.Vib.Pinned.Net
