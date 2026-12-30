import Order.DynamicOffset

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {r : Run} {j : ℕ}
    (G : Net b p y (r.spacing j) r.a.analytic)

lemma deep_distance (hl : 0 < r.spacing j) (pin : b.K.Nonempty) (ge : 1024 ≤ r.a.deepFactor)
    {i : Fin b.free} {k : ℕ} (hd : deep r j p b y i k) :
    12*((4*2^k:ℕ):ℝ) ≤ G.distance (G.root i) := by
  have : Nonempty ↥b.K := ⟨⟨pin.choose,pin.choose_spec⟩⟩
  have pos : G.ext.layout.lift (G.root i).1 = y i := G.ext.positions i
  rw [distance,pos,depth,le_div_iff₀ hl]
  refine le_ciInf fun z => le_trans ?_ (hd.2 z.val z.property)
  push_cast
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [ge]) (by positivity)) hl.le

lemma wall_room (hl : 0 < r.spacing j) (hq : r.a.analytic ≤ 1/100) (tc : TightCoverage r.a.analytic)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    (ge : 1024 ≤ r.a.deepFactor) {i : Fin b.free} {k : ℕ} (hd : deep r j p b y i k) :
    G.chartAt (G.root i) (3*(4*2^k)+1) := by
  have one : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  apply G.chart_of_room hl hq tc fixed pin (r := 16*(2:ℝ)^k) (by linarith only [one])
  · push_cast
    linarith only [one]
  intro z hz
  have pos : G.ext.layout.lift (G.root i).1 = y i := G.ext.positions i
  rw [pos,← mul_assoc]
  refine le_trans ?_ (hd.2 z hz)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [ge]) (by positivity)) hl.le

lemma wall_patch_sum (hl : 0 < r.spacing j) (hi : r.spacing j ≤ 1)
    (hq : r.a.analytic ≤ 1/100) (tc : TightCoverage r.a.analytic)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    (ge : 1024 ≤ r.a.deepFactor) (θ : G.Angles) (k : ℕ) :
    (∑ i ∈ univ.filter (fun i => deep r j p b y i k),
      G.patchBill θ (G.root i) (4*2^k)) ≤ 260000*((2:ℝ)^k)^3 * G.rotationCost θ := by
  have inj : Function.Injective G.root := fun _ _ eq => G.ext.map.injective (congrArg Prod.fst eq)
  rw [← sum_image (f := fun s => G.patchBill θ s (4*2^k)) inj.injOn]
  refine (G.sum_patchBill hl hi pin θ ?_ ?_).trans ?_
  · intro s hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact G.wall_room hl hq tc fixed pin ge (mem_filter.mp hi).2
  · intro s hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact G.deep_distance hl pin ge (mem_filter.mp hi).2
  have one : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have count : ((ball (3*(4*2^k))).card:ℝ) ≤ (25*(2:ℝ)^k)^2 := by
    refine (ball_card _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    push_cast
    linarith only [one]
  have factor : patchFactor (4*2^k) ≤ 32*13*(2:ℝ)^k := by
    unfold patchFactor
    push_cast
    linarith only [one,log_le_sub_one_of_pos (by positivity : 0 < 1+3*(4*(2:ℝ)^k))]
  refine mul_le_mul_of_nonneg_right ?_ (G.rotationCost_nn θ)
  exact (mul_le_mul factor count (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

end Orient.Vib.Pinned.Net
