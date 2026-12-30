import Order.RaySection
import Order.RayTimes
import Order.RayPoint
import Order.RaySamples

/-! A mass estimate on a patch of bounded physical diameter. The
transverse loss is linear in the diameter, independent of the number
of pins and the length of the rays. -/
noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l r : ℝ} {H : ℕ} {a : Params}
  {J : Finset (Fin b.free)} {x : Plane}

lemma ray_charge (hl : 0 < l) (hr : 1 ≤ r) (span : (H:ℝ)*l ≤ p.L)
    (apart : Rec.Apart p (l/4) J y)
    (near : ∀ i ∈ J, sepDist p (y i) x ≤ 4*r*l)
    {E : Fin b.free → ℝ} (he : ∀ i, 0 ≤ E i) :
    raySum p y l J H E ≤ rayCost*r * ∑ i, E i := by
  have visits (z : Plane) :
      ∑ k ∈ range H, ((J.filter fun i => sepDist p (ray l (y i) k) z < 2*l).card:ℝ)
        ≤ rayCost*r := by
    refine (sum_le_sum fun k _ => ray_section hl apart x near k z).trans ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (ray_times hl hr span x z)
      (by norm_num : (0:ℝ) ≤ 37^2)).trans_eq (by unfold rayCost; ring)
  unfold raySum spend
  rw [sum_comm]
  simp_rw [sum_comm (s := J) (t := univ)]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp_rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (visits (y i)) (he i)

namespace Net
variable (G : Net b p y l a.analytic)

theorem parallel_lines (hl : 0 < l) (hq : a.analytic ≤ 1/100) (tc : TightCoverage a.analytic)
    (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free)
    (hr : 1 ≤ r) (hh : 0 < H) (span : (H:ℝ)*l ≤ p.L)
    (near : ∀ i ∈ J, sepDist p (y i) x ≤ 4*r*l) (phys : Bool) (v : InputVec b) :
    let u := (flatten b).symm v
    (H:ℝ) * (∑ i ∈ J, ‖u i‖^2) ≤
      2*rayCost*r * (‖v‖^2 + (H:ℝ)^2 * (41^2*800*G.gradient phys u)) := by
  intro u
  let E := G.localCost phys u
  let D (j : Fin b.free) := ‖u j‖^2
  let X (i : Fin b.free) (k : ℕ) := ‖value b u (scan p y l i k)‖
  let W (i) (k) := ray l (y i) k
  have line (i : Fin b.free) :
      (H:ℝ) * ‖u i‖^2 ≤ 2*(∑ k ∈ range H, spend p y l D (W i k)) +
        2*(H:ℝ)^2 * (∑ k ∈ range H, spend p y l E (W i k)) := by
    have h := line_mass (X i) hh
    rw [show X i 0 = ‖u i‖ by simp [X,scan,value]] at h
    exact h.trans (add_le_add
      (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
        G.scan_mass hl hq (by omega) ok u i k) (by norm_num))
      (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
        G.scan_cost hl hq tc buf ok card phys u i k) (by positivity)))
  have sep := (G.free_apart hl hq card).mono (subset_univ J)
  have d : raySum p y l J H D ≤ rayCost*r*‖v‖^2 :=
    (ray_charge hl hr span sep near (fun _ => sq_nonneg _)).trans_eq
      (congrArg (rayCost*r*·) (unflatten_mass b v))
  have rp := zero_lt_one.trans_le hr
  have e := (ray_charge hl hr span sep near (G.localCost_nn phys u)).trans
    (mul_le_mul_of_nonneg_left (G.local_total phys u) (mul_pos rayCost_pos rp).le)
  have h := sum_le_sum (s := J) (fun i _ => line i)
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at h
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2*(H:ℝ)^2))).trans_eq (by ring))

end Net
end Orient.Vib.Pinned
