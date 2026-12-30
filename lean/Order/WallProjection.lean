import Order.WallRoots

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {r : Run} {j : ℕ}
    (G : Net b p y (r.spacing j) r.a.analytic)

lemma wall_projection (hl : 0 < r.spacing j) (hq : r.a.analytic ≤ 1/100)
    (tc : TightCoverage r.a.analytic) (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (pin : b.K.Nonempty) (ge : 1024 ≤ r.a.deepFactor) (hb : 0 < r.a.b) (beta : 0 < r.a.β)
    (θ : G.Angles) (n : ℕ) (z : InputVec b) :
    6*G.offsetWalls r.a θ n (testsAt r j p b y) z =
      ∑ d : TestType (r.a.topBit j), ∑ s ∈ G.wallRoots d.1.val,
        wallShift r.a n d.2 (G.chartError θ s) (G.naturalRead s z) := by
  rw [offsetWalls,tests_split (p := p) (y := y) (r := r) (j := j)
    (fun i => G.wallOffset r.a θ n i z),Fintype.sum_sigma,Fintype.sum_sigma,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  change 6*(∑ d : Mod.Test k.val, ∑ i ∈ univ.filter (fun i => deep r j p b y i k.val),
    G.wallOffset r.a θ n (i,⟨k,d⟩) z) =
      ∑ d : Mod.Test k.val, ∑ s ∈ G.wallRoots k.val,
        wallShift r.a n d (G.chartError θ s) (G.naturalRead s z)
  conv_lhs => rw [sum_comm,mul_sum]
  conv_rhs => rw [sum_comm,wallRoots,sum_product,sum_image G.ext.map.injective.injOn]
  refine sum_congr rfl fun i hi => ?_
  have chart := G.wall_room hl hq tc fixed pin ge (mem_filter.mp hi).2
  have atRoot (d : Mod.Test k.val) :
      wallShift r.a n d (G.chartError θ (G.root i)) (G.naturalRead (G.root i) z) =
        G.wallOffset r.a θ n (i,⟨k,d⟩) z := by
    rw [wallShift,chartError,G.local_root,map_sub,test_ideal,sub_zero]
    rfl
  let path (s : G.Sites) (t : ℝ) := G.naturalRead s z + t • (√r.a.β • G.chartError θ s)
  let F (g : ℝ → ℝ) := deriv (fun t => Radial.cut (Radial.join n) (g t)) 0
  have same (a : Fin 6) :
      (∑ d : Mod.Test k.val, wallShift r.a n d (G.chartError θ (G.ext.map i,a))
        (G.naturalRead (G.ext.map i,a) z)) =
      ∑ d : Mod.Test k.val, G.wallOffset r.a θ n (i,⟨k,d⟩) z := by
    simp_rw [← atRoot,wall_shift_deriv hb beta]
    refine aligned_wall r.a k.val (path (G.ext.map i,a)) (path (G.root i)) a
      (symmetry a false).Q ?_ F
    intro t v hv
    simp only [path,Pi.add_apply,Pi.smul_apply,map_add,map_smul,
      G.read_oriented a chart z v hv,G.error_oriented a chart θ v hv]
  simp only [same,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

end Orient.Vib.Pinned.Net
