import Order.PairSlots

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l R : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

lemma touched_routed (hl : 0 < l) (ok : Buffered a p b y l) (buf : 64*R ≤ (a.buffer:ℝ))
    {s : G.Sites} {v : Lattice} (mem : s ∈ G.pairRoots R v) (touch : G.touches s v) :
    G.routed s v := by
  rcases (mem_filter.mp mem).2 with near | routed
  · intro bad
    obtain ⟨z,hz,dist⟩ := (mem_filter.mp bad).2
    have cap : 2*(hex v:ℝ)*l + 50*‖pt v‖*l ≤ (a.buffer:ℝ)*l := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right
        (by linarith only [route_length v,near,buf,norm_nonneg (pt v)]) hl.le
    rcases touch with left | right
    · exact (G.ext.pin_distance ok _ left z hz).not_ge
        (by linarith only [dist,cap,show 0 ≤ 2*(hex v:ℝ)*l by positivity])
    have travel := move_dist G.frame hl s v
    rw [p.sep_symm] at travel
    exact (G.ext.pin_distance ok _ right z hz).not_ge
      ((p.sep_triangle _ (G.ext.layout.lift s.1) _).trans ((add_le_add travel dist.le).trans cap))
  exact routed

lemma moved_length (hl : 0 < l) (hq : a.analytic ≤ 1/100) (tc : TightCoverage a.analytic)
    (ok : Buffered a p b y l) (buf : 64*R ≤ (a.buffer:ℝ)) (θ : G.Angles)
    {s : G.Sites} {v : Lattice} (hv : v ≠ 0) (mem : s ∈ G.pairRoots R v)
    (touch : G.touches s v) :
    l/2*‖pt v‖ ≤ ‖triPoint l v + G.chartError θ s v‖ := by
  have len := G.routed_length hl hq tc true s v (Mod.tri_le hv 1)
    (G.touched_routed hl ok buf mem touch)
  rw [chartError,Pi.sub_apply,add_sub_cancel,Function.comp_apply,LinearIsometryEquiv.norm_map]
  simpa only [edge,reference,↓reduceIte,offset_zero,sub_zero] using len

end Orient.Vib.Pinned.Net
