import Order.VolumeSourceCost
import Orient.Evo.Low.Mixed

/-! The exterior part of a first-order charge. Use the total price for
a site close to the boundary, and the periodic sixth-power tail otherwise. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Volume.Source
open Concrete Thin

def multiplier (r : Run) (j : ℕ) (B : ℝ) :=
  r.B₀ j ^ 2 * (r.a.R j:ℝ)^8 * (1+B)

def allowance (r : Run) (j : ℕ) (D : Disc) (x : Plane) (B : ℝ) :=
  r.a.δ j * multiplier r j B * (r.a.R j:ℝ)^2 * weight D x

def boundaryCost (a : Params) := (1+400*K₀ a)^4
def remoteCost (a : Params) (Q : ℝ) := Q * Flow.chargeCount * Flow.factor a * tailCost
def outsideCost (a : Params) (Q : ℝ) := boundaryCost a + remoteCost a Q

variable {r : Run} {j : ℕ} {p : Period} {D : Disc} {x : Plane} {B Q : ℝ}

lemma allowance_nn (dn : 0 ≤ r.a.δ j) (bn : 0 ≤ B) (D : Disc) (x : Plane) :
    0 ≤ allowance r j D x B := by
  have := weight_nn D x
  unfold allowance multiplier
  positivity

private lemma boundary_one (a : Params) : 1 ≤ boundaryCost a := by
  have := Swap.K_large a
  exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))

private lemma remote_nn (a : Params) (hn : 1 ≤ Q) : 0 ≤ remoteCost a Q := by
  have := Flow.factor_one a
  have := Flow.chargeCount_pos
  have := tailCost_nn
  unfold remoteCost
  positivity

lemma outsideCost_nn (a : Params) (hn : 1 ≤ Q) : 0 ≤ outsideCost a Q :=
  add_nonneg (zero_le_one.trans (boundary_one a)) (remote_nn a hn)

private lemma pair_tree (p : Period) (z y : Plane) : flowTree p [z,y] = K6 p y z := by
  have idx : (fun i : Fin 2 => ((i,none) : Op 2)) = ![(0,none),(1,none)] := by
    funext i
    fin_cases i <;> rfl
  change tree p (fun i : Fin 2 => [z,y].get i) (fun i => (i,none)) = _
  rw [idx, Low.tree_two]
  rfl

private lemma one_tree (p : Period) (x : Plane) : flowTree p [x] = 1 := by
  simp [flowTree, tree, Finset.filter_singleton]

private lemma near_weight (h : Flow.Source.Scale r j p Q)
    (hx : x ∈ Metric.closedBall D.z D.R) (close : D.R - ‖x-D.z‖ ≤ 4*nearRadius r.a j) :
    1 ≤ boundaryCost r.a * (r.a.R j:ℝ)^8 * weight D x := by
  have rn := h.rn
  have kn := Swap.K_large r.a
  have dp := zero_lt_one.trans_le (depth_one hx)
  have b : depth D x ≤ (1+400*K₀ r.a)*(r.a.R j:ℝ) := by
    unfold nearRadius at close
    unfold depth
    linarith
  have pow : (depth D x)^4 ≤ boundaryCost r.a * (r.a.R j:ℝ)^8 := by
    refine (pow_le_pow_left₀ dp.le b 4).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rn (by decide))
      (zero_le_one.trans (boundary_one _))
  have nonneg := (pow_nonneg dp.le 4).trans pow
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (depth_le_weight D x) nonneg)
  rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
  exact pow

private lemma near_price (h : Flow.Source.Scale r j p Q) (cb : r.a.C ≤ r.B₀ j)
    (e : Plane ≃ᵢ Plane) (bn : 0 ≤ B) (hx : x ∈ Metric.closedBall D.z D.R)
    (close : D.R - ‖x-D.z‖ ≤ 4*nearRadius r.a j) :
    Flow.Source.massFactor r j Q *
      (∫ z in outside r.a j D e p, Flow.price r j p z [e x]) ≤
      boundaryCost r.a * allowance r j D x B := by
  obtain ⟨int, bound⟩ := h.price_bound (L := [e x]) le_rfl (by simp)
  rw [one_tree, mul_one] at bound
  have sub : outside r.a j D e p ⊆ p.domain := sdiff_subset
  have le := setIntegral_mono_set int (ae_of_all _ fun z => Flow.price_nn _ _ _ z _ h.bn)
    (Eventually.of_forall fun _ hz => sub hz)
  refine ((mul_le_mul_of_nonneg_left le h.mass_nn).trans bound).trans ?_
  change r.a.C*r.a.δ j*r.B₀ j*(r.a.R j:ℝ)^2 ≤ _
  have dn := h.dn
  have base := h.bn
  calc
    _ ≤ r.B₀ j*r.a.δ j*r.B₀ j*(r.a.R j:ℝ)^2 := by gcongr
    _ ≤ r.B₀ j*r.a.δ j*r.B₀ j*(r.a.R j:ℝ)^2 *
        ((boundaryCost r.a * (r.a.R j:ℝ)^8 * weight D x) * (1+B)) :=
      le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le (near_weight h hx close) (le_add_of_nonneg_right bn))
    _ = _ := by unfold allowance multiplier; ring

private lemma far_price (h : Flow.Source.Scale r j p Q) (hp : 8*D.R ≤ p.L)
    (e : Plane ≃ᵢ Plane) (bn : 0 ≤ B) (hx : x ∈ Metric.closedBall D.z D.R)
    (deep : 4*nearRadius r.a j ≤ D.R - ‖x-D.z‖) :
    Flow.Source.massFactor r j Q *
      (∫ z in outside r.a j D e p, Flow.price r j p z [e x]) ≤
      remoteCost r.a Q * allowance r j D x B := by
  let A := outside r.a j D e p
  have eq : (∫ z in A, Flow.price r j p z [e x]) =
      ∫ z in A, Flow.factor r.a * r.B₀ j * ((r.a.R j:ℝ)^2 * K6 p (e x) z) := by
    refine setIntegral_congr_fun (outside_meas ..) fun z hz => ?_
    change Flow.first r j p z (e x) = _
    rw [Flow.first, ite_eq_right (not_close e deep hz), zero_add, pair_tree]
  have dp := zero_lt_one.trans_le (depth_one hx)
  have cut : (∫ z in A, K6 p (e x) z) ≤ tailCost * weight D x := by
    refine (periodic_tail h.big (inside_meas ..) (inside_small r.a j hp e) (e x) dp
      (fun _ hu => (far e deep hu).2)).trans ?_
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (depth_le_weight D x) tailCost_nn
  rw [eq, integral_const_mul, integral_const_mul]
  have rn := h.rn
  have base := h.bn
  have fn := Flow.factor_one r.a
  have wn := weight_nn D x
  have dn := h.dn
  have cn := remote_nn r.a h.pn
  calc
    _ ≤ Flow.Source.massFactor r j Q *
        (Flow.factor r.a * r.B₀ j * ((r.a.R j:ℝ)^2 * (tailCost * weight D x))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left cut (sq_nonneg _)) (by positivity)) h.mass_nn
    _ = remoteCost r.a Q * (r.a.δ j * r.B₀ j * (r.a.R j:ℝ)^2 * weight D x) := by
      unfold Flow.Source.massFactor remoteCost
      ring
    _ ≤ _ := by
      have b : r.B₀ j ≤ multiplier r j B :=
        (le_self_pow₀ base (by decide : 2 ≠ 0)).trans
          ((le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ rn (n := 8))).trans
            (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right bn)))
      unfold allowance
      gcongr

theorem exterior_price (h : Flow.Source.Scale r j p Q) (cb : r.a.C ≤ r.B₀ j)
    (hp : 8*D.R ≤ p.L) (e : Plane ≃ᵢ Plane) (bn : 0 ≤ B) (hx : x ∈ Metric.closedBall D.z D.R) :
    Flow.Source.massFactor r j Q *
      (∫ z in outside r.a j D e p, Flow.price r j p z [e x]) ≤
      outsideCost r.a Q * allowance r j D x B := by
  have nn := allowance_nn h.dn bn D x
  rw [outsideCost, add_mul]
  rcases le_total (D.R - ‖x-D.z‖) (4*nearRadius r.a j) with close | deep
  · exact le_add_of_le_of_nonneg (near_price h cb e bn hx close)
      (mul_nonneg (remote_nn r.a h.pn) nn)
  exact le_add_of_nonneg_of_le (mul_nonneg (zero_le_one.trans (boundary_one _)) nn)
    (far_price h hp e bn hx deep)

end Orient.Evo.Volume.Source
