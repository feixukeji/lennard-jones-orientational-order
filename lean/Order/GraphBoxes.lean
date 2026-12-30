import Order.GraphDrive

/-! The graph and the torus are placed in a common Euclidean patch.
All smaller collars read the restrictions of the same two embeddings. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Block FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q c C t B : ℝ}
    {F : b.Space → ℝ} {a : Params} {G : Net b p y l q}
    {s : G.Sites} {m n M L : ℕ} {I : Finset (TestIndex b m)}
    {U : Correction} {e E : ℝ}

set_option maxHeartbeats 1000000 in
theorem graph_boxes (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (pt : 0 < t)
    (hm : 16 ≤ M) (openP : G.openAt s M) (ref : Mod.Valid a U l e E L) (le : M ≤ L)
    (top reg : ℕ) (big : 6 ≤ B) (graph : 48 ≤ B*c) (torus : 48 ≤ B*e)
    {h : ℕ} (many : 12 ≤ h) (size : (M:ℝ)^2 ≤ growth^h)
    (eq : collar M 0 = Block.square (patchSize M))
    (half : ∀ j, 2*margin M j ≤ patchSize M)
    (inc : ∀ j < h, collar M j ⊆ collar M (j+1))
    (step : ∀ j < h, ∀ {N : ℕ} (f : Lattice → Fin N) (A : Vec (N*2) →ₗᵢ[ℝ] InputVec b)
        (r : Fin N ↪ Vib.Sites L) (i : Vib.Sites L),
        G.Reads (collar M (j+1)) s f A → Covers (collar M (j+1)) f r i →
        Nonempty (Layer (P.chart pt A) (ref.chart top reg pt (Mod.embed r))
          B M (√(2*t)) j (region (collar M j) f) (region (collar M (j+1)) f))) :
    ∃ (N : ℕ) (f : Lattice → Fin N) (A : Vec (N*2) →ₗᵢ[ℝ] InputVec b)
        (r : Fin N ↪ Vib.Sites L) (i : Vib.Sites L),
      G.Reads (Block.square (patchSize M)) s f A ∧ Covers (Block.square (patchSize M)) f r i ∧
      CommonBox (P.chart pt A) (ref.chart top reg pt (Mod.embed r))
        (region (Block.square (patchSize M)) f) B M (√(2*t)) := by
  let D := collar M h
  have sub (j) (hj : j ≤ h) : collar M j ⊆ D := by
    induction hj using Nat.decreasingInduction with
    | self => exact Finset.Subset.refl _
    | of_succ j hj ih => exact (inc j hj).trans ih
  have inner : Block.square (patchSize M) ⊆ D := by rw [← eq]; exact sub _ (Nat.zero_le _)
  have live := (patch_nonempty M).mono inner
  let f := number D live
  have room : D ⊆ ball M := expand_fit hm (half h)
  obtain ⟨A,read⟩ := G.read_embedding openP room live
  have fit : Fits D L := enlarged_fits (by have := (scale_bounds hm).1; have := half h; omega)
  have pos : 0 < L := by omega
  let i : Vib.Sites L := (⟨0,pos⟩,⟨0,pos⟩)
  let r := placement pos fit i
  have cov : Covers D f r i := covers pos fit i live
  refine ⟨D.card,f,A,r,i,read.mono inner,cov.mono inner,by linarith only [big],
    by exact_mod_cast (show 1 ≤ M by omega),sqrt_nonneg _,h,many,size,
    (fun j => region (collar M j) f),congrArg (fun S => region S f) eq,?_,?_⟩
  · exact graph_rough bound hc hC P pt hm (half h) openP read ref le cov top reg big graph torus
  intro j hj
  exact step j hj f A r i (read.mono (sub _ hj)) (cov.mono (sub _ hj))

end Orient.Vib.Pinned.Net
