import Order.WallAlignment

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {r : Run} {j : ℕ}
    (G : Net b p y (r.spacing j) r.a.analytic)

def wallRoots (k : ℕ) : Finset G.Sites :=
  (univ.filter fun i => deep r j p b y i k).image G.ext.map ×ˢ univ

lemma wallRoots_sub (k : ℕ) : G.wallRoots k ⊆ G.activeSpokes := by
  intro s hs
  obtain ⟨i,_,eq⟩ := mem_image.mp (mem_product.mp hs).1
  exact mem_product.mpr ⟨mem_image.mpr ⟨i,mem_univ _,eq⟩,mem_univ _⟩

lemma wallRoots_all (hl : 0 < r.spacing j) (ge : 1024 ≤ r.a.deepFactor)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i)))
    (card : (b.placed p y).card = b.fixed+b.free) {k : ℕ} (hk : k ≤ r.a.topBit j)
    (s : G.Sites) (high : r.a.deepFactor*2^k ≤ G.distance s) : s ∈ G.wallRoots k := by
  have pos : 0 < r.a.deepFactor := by linarith
  have live := G.positive_active hl fixed card s (lt_of_lt_of_le (by positivity) high)
  obtain ⟨i,_,eq⟩ := mem_image.mp live
  refine mem_product.mpr ⟨mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hk,?_⟩,eq⟩,mem_univ _⟩
  intro x hx
  rw [distance,← eq,G.ext.positions,depth,le_div_iff₀ hl] at high
  exact high.trans (ciInf_le (Finite.bddBelow_range _) (⟨x,hx⟩ : ↥b.K))

lemma wallRoots_bill (hl : 0 < r.spacing j) (hi : r.spacing j ≤ 1)
    (hq : r.a.analytic ≤ 1/100) (tc : TightCoverage r.a.analytic)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    (ge : 1024 ≤ r.a.deepFactor) (θ : G.Angles) (k : ℕ) :
    (∑ s ∈ G.wallRoots k, G.patchBill θ s (4*2^k)) ≤
      260000*((2:ℝ)^k)^3 * G.rotationCost θ := by
  have aligned (s) (hs : s ∈ G.wallRoots k) :
      ∃ i, deep r j p b y i k ∧ G.distance (G.root i) = G.distance s := by
    obtain ⟨i,mem,eq⟩ := mem_image.mp (mem_product.mp hs).1
    exact ⟨i,(mem_filter.mp mem).2,by unfold distance root; simp only [eq]⟩
  have one : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have chart (s) (hs : s ∈ G.wallRoots k) : G.chartAt s (3*(4*2^k)+1) := by
    obtain ⟨i,mem,eq⟩ := mem_image.mp (mem_product.mp hs).1
    apply G.chart_of_room hl hq tc fixed pin (r := 16*(2:ℝ)^k) (by linarith only [one])
    · push_cast
      linarith only [one]
    intro z hz
    rw [← eq,G.ext.positions,← mul_assoc]
    refine le_trans ?_ ((mem_filter.mp mem).2.2 z hz)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [ge]) (by positivity)) hl.le
  have dep (s) (hs : s ∈ G.wallRoots k) : 12*((4*2^k:ℕ):ℝ) ≤ G.distance s := by
    obtain ⟨i,mem,eq⟩ := aligned s hs
    exact (G.deep_distance hl pin ge mem).trans_eq eq
  have count : ((ball (3*(4*2^k))).card:ℝ) ≤ (25*(2:ℝ)^k)^2 := by
    refine (ball_card _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    push_cast
    linarith only [one]
  have factor : patchFactor (4*2^k) ≤ 32*13*(2:ℝ)^k := by
    unfold patchFactor
    push_cast
    linarith only [one,log_le_sub_one_of_pos (by positivity : 0 < 1+3*(4*(2:ℝ)^k))]
  refine (G.sum_patchBill hl hi pin θ chart dep).trans ?_
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul factor count (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring))
    (G.rotationCost_nn θ)

lemma read_oriented {k : ℕ} {i : Fin b.free} (a : Fin 6)
    (chart : G.chartAt (G.root i) (3*(4*2^k)+1)) (z : InputVec b)
    (v : Lattice) (hv : v ∈ ball (4*2^k)) :
    (symmetry a false).Q (G.naturalRead (G.ext.map i,a) z v) =
      G.naturalRead (G.root i) z (turn a false v) := by
  have len : hex (0:Lattice)+hex v ≤ 3*(4*2^k)+1 := by
    rw [show hex (0:Lattice) = 0 from rfl]
    have := Rec.Fibre.in_ball.mp hv
    omega
  have start : G.oriented (G.root i) (0,a) = (G.ext.map i,a) := Prod.ext rfl (zero_add a)
  rw [G.natural_read,G.natural_read,← start,G.chart_rotated _ chart len,move_zero,
    LinearIsometryEquiv.apply_symm_apply]

lemma error_oriented {k : ℕ} {i : Fin b.free} (a : Fin 6)
    (chart : G.chartAt (G.root i) (3*(4*2^k)+1)) (θ : G.Angles)
    (v : Lattice) (hv : v ∈ ball (4*2^k)) :
    (symmetry a false).Q (G.chartError θ (G.ext.map i,a) v) =
      G.chartError θ (G.root i) (turn a false v) := by
  have len : hex (0:Lattice)+hex v ≤ 3*(4*2^k)+1 := by
    rw [show hex (0:Lattice) = 0 from rfl]
    have := Rec.Fibre.in_ball.mp hv
    omega
  have start : G.oriented (G.root i) (0,a) = (G.ext.map i,a) := Prod.ext rfl (zero_add a)
  have step := G.chart_shifted _ chart len a
  rw [start,zero_add,offset_zero,sub_zero] at step
  have axes (x : Plane) : (symmetry a false).Q (G.localAxes θ (G.ext.map i,a) x) =
      G.localAxes θ (G.root i) x := by
    rw [G.local_root]
    exact LinearIsometryEquiv.apply_symm_apply _ _
  have link : pt (turn a false v) = (symmetry a false).Q (pt v) := by
    rw [← symmetry_index,LatticeSymmetry.comm]
  simp only [chartError,Pi.sub_apply,Function.comp_apply,map_sub,step,axes]
  rw [pt_scale,pt_scale (r.spacing j) (turn a false v),link,map_smul]

end Orient.Vib.Pinned.Net
