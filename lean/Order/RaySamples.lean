import Order.Ray

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

include G in
lemma scan_mass (hl : 0 < l) (hq : a.analytic ≤ 1/100) (buf : 2 ≤ a.buffer)
    (ok : Buffered a p b y l) (u : b.Space) (i : Fin b.free) (k : ℕ) :
    ‖value b u (scan p y l i k)‖^2 ≤
      spend p y l (fun j => ‖u j‖^2) (ray l (y i) k) := by
  cases e : scan p y l i k with
  | inl _ =>
    simp [value]
    exact spend_nn (fun j => sq_nonneg ‖u j‖) _
  | inr j =>
    have near := scan_near p y l i k
    rw [e] at near
    have dist := G.closest_free hl hq buf ok near
    have inside : sepDist p (ray l (y i) k) (y j) < 2*l := by
      rw [p.sep_symm]
      linarith only [dist, hl]
    unfold spend
    rw [← sum_filter]
    exact single_le_sum (f := fun r => ‖u r‖^2) (fun _ _ => sq_nonneg _)
      (mem_filter.mpr ⟨mem_univ j, inside⟩)

lemma scan_cost (hl : 0 < l) (hq : a.analytic ≤ 1/100) (tc : TightCoverage a.analytic)
    (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free)
    (phys : Bool) (u : b.Space) (i : Fin b.free) (k : ℕ) :
    (‖value b u (scan p y l i (k+1))‖ - ‖value b u (scan p y l i k)‖)^2 ≤
      spend p y l (G.localCost phys u) (ray l (y i) k) := by
  exact G.mesh_step (X := fun j => ‖value b u j‖) hl hq (by omega) ok
    (G.localCost_nn phys u) (by simp [value]) (G.short_travel hl hq tc buf ok card phys u)
    (scan_near p y l i k) (scan_near p y l i (k+1)) (ray_step hl (y i) k)

end Orient.Vib.Pinned.Net
