import Order.GraphCore

noncomputable section
open LJ LJ.Local Finset Real
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q B : ℝ} (G : Net b p y l q)

theorem active_chart (hl : 0 < l) (hb : 5 ≤ B) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (good : ∀ i, Good l q (lifted b p y) (p.wrap (y i))) (hq : q ≤ 1/100)
    {k : ℕ} {i : Fin b.free} (m : i ∈ interiorSites p b y B l k) (j : Fin 6) :
    let s : G.Sites := (G.ext.map i,j)
    ∃ c : AtRoot p b y l (Root.chartSize B k) i, ∃ σ : LatticeSymmetry,
      ∀ v ∈ insert 0 (offsets (B*2^k)),
        c.atIndex (σ.σ v) = y i + offset G.frame s v ∧
        p.wrap (c.atIndex (σ.σ v)) = p.wrap (G.ext.layout.lift (move G.frame v s).1) := by
  intro s
  have core : s ∈ G.core B k :=
    mem_product.mpr ⟨mem_image_of_mem G.ext.map m, mem_univ _⟩
  obtain ⟨c,⟨d⟩,e,sub⟩ := G.core_subchart hl hb tc fixed good hq core
  let a := s.2 + d.angle 0
  let σ := symmetry a false
  have first : d.directed 0 a = s := by simp [DiscFrame.directed, a, d.origin]
  have bp : 0 < B := by linarith
  have up : 0 < discRadius B k := by unfold discRadius; positivity
  have ep : 0 < Root.chartSize B k := by unfold Root.chartSize; positivity
  unfold AtRoot
  rw [← G.ext.same, ← G.ext.positions i]
  refine ⟨e, σ, ?_⟩
  intro v hv
  have agree : e.atIndex (σ.σ v) = c.atIndex (σ.σ v) := by
    rcases mem_insert.mp hv with rfl | h
    · rw [σ.zero, chart_origin hl ep e, chart_origin hl up c]
    apply sub
    rw [← σ.offsets_image (B*2^k)]
    exact mem_image_of_mem _ h
  have size : (hex v:ℝ) ≤ 3/5*discRadius B k := by
    refine (Nat.cast_le.mpr (reach_mem bp.le hv)).trans ?_
    linarith only [reach_room hb k, Nat.cast_nonneg (α := ℝ) (reachSize B k)]
  have inside : ‖pt (σ.σ v)‖ ≤ 3/5*discRadius B k := by
    rw [σ.comm, σ.Q.norm_map]
    exact (Rec.Fibre.Mesh.point_hex v).trans size
  obtain ⟨mv,off⟩ := disc_path d G.frame 0 a v (by
    rw [pt, triPoint_zero, norm_zero, zero_add]
    exact size)
  rw [zero_add, first, ← symmetry_index] at mv off
  rw [agree]
  constructor
  · rw [off, chart_origin hl up c, add_sub_cancel]
  · rw [mv, d.place _ inside, wrap_add]
    exact p.wrap_of_mem (p.wrap_spec _).1

end Orient.Vib.Pinned.Net
