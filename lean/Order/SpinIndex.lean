import Order.SpinWall

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l c C t B r : ℝ} {a : Params}
    (G : Net b p y l a.analytic) {M : ℕ}
    {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)}

theorem root_layer (hl : 0 < l) (low : l ≤ p.L) (hp : p.L = M*l)
    (hq : a.analytic ≤ 1/100) (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer)
    (ok : Buffered a p b y l) (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t)
    (hr : 0 < r) (J : Finset (Fin b.free)) (θ : G.Angles) (d : TestType m)
    (point : ∀ i ∈ J, let μ := probability (P.energy t)
      let f := fun z => G.wallSpin a θ n (i,d) z z
      Integrable f μ ∧ |∫ z, f z ∂μ| ≤
        r*(G.patchBill θ (G.root i) (4*2^d.1.val)+(((2:ℝ)^d.1.val)^2)⁻¹))
    (test : ∀ D ⊆ J, ∀ ρ : ℝ, 0 < ρ → (∀ i ∈ D, ρ ≤ G.distance (G.root i)) →
      ∀ u : InputVec b, (∀ i, ‖(flatten b).symm u i‖ ≤ 2) →
      let f := fun z => ∑ i ∈ D, G.wallSpin a θ n (i,d) z u
      let μ := probability (P.energy t)
      MemLp f 2 μ ∧ varianceCost μ f ≤
        r^2 * (∑ i ∈ D, G.patchBill θ (G.root i) (4*2^d.1.val))/ρ^2) :
    |∑ i ∈ J, ∫ z, G.wallSpin a θ n (i,d) z z ∂probability (P.energy t)| ≤
      r*(1024*(∑ i ∈ J, G.patchBill θ (G.root i) (4*2^d.1.val)) +
        rotationOverhead c*b.depth p l y) := by
  have inj : Function.Injective G.root := fun _ _ eq => G.ext.map.injective (congrArg Prod.fst eq)
  have active : J.image G.root ⊆ G.activeSpokes := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    exact mem_product.mpr ⟨mem_image_of_mem G.ext.map (mem_univ i), mem_univ _⟩
  let Y (s : G.Sites) := G.patchBill θ s (4*2^d.1.val)
  let L (s : G.Sites) (z : InputVec b) : InputVec b →L[ℝ] ℝ :=
    if h : ∃ i, G.root i = s then G.wallSpin a θ n (h.choose,d) z else 0
  have at_root (i : Fin b.free) (z : InputVec b) :
      L (G.root i) z = G.wallSpin a θ n (i,d) z := by
    have h : ∃ j, G.root j = G.root i := ⟨i, rfl⟩
    unfold L
    rw [dite_eq_left h, inj h.choose_spec]
  have scale : 1 ≤ (2:ℝ)^d.1.val := one_le_pow₀ (by norm_num)
  have layer := G.rotation_layer hl low hp hq tc buf ok card pin fixed bound hc hC P ht
    scale hr (J.image G.root) active Y (fun _ => G.patchBill_nn ..) L
    (by
      intro s hs z u eq
      obtain ⟨i, _, rfl⟩ := mem_image.mp hs
      rw [at_root]
      exact G.spin_support a θ n (i,d) z u eq)
    (by
      intro s hs
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
      simp only [at_root]
      exact point i hi)
    (by
      intro E sub ρ hρ deep u hu
      let D := J.filter fun i => G.root i ∈ E
      have image : E = D.image G.root := by
        ext s
        constructor
        · intro hs
          obtain ⟨i, hi, rfl⟩ := mem_image.mp (sub hs)
          exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hs⟩, rfl⟩
        intro hs
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
        exact (mem_filter.mp hi).2
      have depth (i) (hi : i ∈ D) := deep (G.root i) (mem_filter.mp hi).2
      simp only [image, sum_image inj.injOn, at_root]
      exact test D (filter_subset _ _) ρ hρ depth u hu)
  simpa only [sum_image inj.injOn, at_root] using layer

end Orient.Vib.Pinned.Net
