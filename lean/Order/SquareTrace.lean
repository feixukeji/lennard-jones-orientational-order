import Order.OpenBands

/-! The local trace comparison with a common box, for a free square
on the pinned graph and a square of the complete reference crystal. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Block FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l c C t : ℝ}
    {F : b.Space → ℝ} {a : Params} {G : Net b p y l a.analytic}
    {m n M N d k : ℕ} {I : Finset (TestIndex b m)} {s : G.Sites}
    {f : Lattice → Fin N} {A : Vec (N*2) →ₗᵢ[ℝ] InputVec b}

lemma constant_band (hl : 0 < l) (hp : p.L = M*l) (hm : 0 < M)
    (hq : a.analytic ≤ 1/100) (tc : TightCoverage a.analytic)
    (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free)
    (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : startMass M ≤ t) (pt : 0 < t)
    (fit : 2*16^k ≤ d) (openP : G.openAt s d)
    (read : G.Reads (Block.square (16^k)) s f A)
    (small : √(2*t)*16^(k+1) < 1) :
    (levels (16^(k+1)) f 0).avg (P.chart pt A) ≤ 2*meanCost c/(√(2*t)*16^k) := by
  have size : √(2*t) ≤ 1 := (le_mul_of_one_le_right (sqrt_nonneg _)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16))).trans small.le
  have := meanCost_pos hc
  rw [mul_div_assoc]
  apply Band.Dual.bound brascampLieb
  refine level_dual f (P.chart pt A) 0 (by positivity) ?_
  intro w z v hv
  rw [scale_exact] at hv
  rw [Block.part,Block.proj,scale_exact,Block.full (by positivity) hv]
  have eq : Concrete.mean (Block.square (16^k)) (Block.field f (evaluate A w)) =
      Concrete.mean (Block.square (16^k)) (G.readPatch s ((flatten b).symm w)) :=
    congrArg (_ • ·) (sum_congr rfl (read w))
  change ‖Concrete.mean _ (Block.field f (evaluate A w))‖^2 ≤ _
  rw [eq]
  simpa only [Nat.cast_pow,Nat.cast_ofNat,MassPath.chart] using
    mean_dual hl hp hm hq tc buf ok card bound hc hC P ht size
      (by positivity : 0 < 16^k) fit openP z w

set_option maxHeartbeats 1000000 in
theorem square_trace (hl : 0 < l) (hp : p.L = M*l) (hm : 0 < M)
    (hq : a.analytic ≤ 1/100) (tc : TightCoverage a.analytic)
    (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free)
    (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : startMass M ≤ t) (pt : 0 < t)
    (fit : 2*16^k ≤ d) (openP : G.openAt s d)
    (read : G.Reads (Block.square (16^k)) s f A)
    {L : ℕ} {U : Correction} {e E B : ℝ} {i : Vib.Sites L} {j : Fin N ↪ Vib.Sites L}
    (ref : Mod.Valid a U l e E L) (le : 16^(k+1) ≤ L)
    (cover : Covers (Block.square (16^k)) f j i)
    (budget : traceFactor (c/2) ≤ B) (budget' : traceFactor e ≤ B)
    (top reg : ℕ)
    (box : CommonBox (P.chart pt A) (ref.chart top reg pt (Mod.embed j))
      (region (Block.square (16^k)) f) B (16^(k+1)) (√(2*t))) :
    G.tileValue (G.traceGap (probability (P.energy t))
      (trace (regularBase a U top l reg (M := L)) t)) k s ≤ price (tracePrice c B) t k := by
  let r := 16^(k+1)
  have big : 16 ≤ r := Nat.le_self_pow (by omega) _
  have size : patchSize r = 16^k := scale_exact k
  have fit' : 2*patchSize r ≤ d := size.symm ▸ fit
  have read' : G.Reads (Block.square (patchSize r)) s f A := by rw [size]; exact read
  have cover' : Covers (Block.square (patchSize r)) f j i := by rw [size]; exact cover
  have enough := (traceFactor_large ref.forms.lo).trans budget'
  rw [read_gap P pt _ read,ref.trace_bands top reg pt j
    (card_pos.mpr (patch_nonempty r)) (resolution_identity r f)]
  refine box_price hc pt k f (P.chart pt A) (ref.chart top reg pt (Mod.embed j)) enough box
    (constant_band hl hp hm hq tc buf ok card bound hc hC P ht pt fit openP read) ?_
  intro h hj use
  have needed : h ≠ 0 ∨ 1 ≤ √(2*t)*(r:ℝ) := by
    unfold r
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact use
  have left := graph_bands hl big fit' openP read' P pt hc budget
    (lattice_lower bound hc hC P pt) hj needed
  have right := local_dual big pt ref.forms.lo budget' f (ref.chart top reg pt (Mod.embed j))
    (fun z => Mod.edges ((Mod.pack L).symm z)) (fun _ => Mod.edges_nn _)
    (ref.lower top reg t 0) (torus_forms ref big le pt top reg cover') hj needed
  unfold r at left right
  rw [Nat.cast_pow,Nat.cast_ofNat] at left right
  exact ⟨left,right⟩

end Orient.Vib.Pinned.Net
