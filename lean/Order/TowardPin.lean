import Order.FanDescent
import Order.PinNeighbor
import Order.GreedyEnergy
import Order.AverageGradient

/-! A decreasing path to a pin controls the norm at its starting point.
The path can stop at any earlier pin. This works in either coordinate
system because each change of axes preserves the norm. -/
noncomputable section
open LJ LJ.Local Finset Real
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

lemma step_towards (hl : 0 < l) (hq : a.analytic ≤ 1/100)
    (buf : 2 ≤ a.buffer) (ok : Buffered a p b y l)
    (i : Fin G.ext.layout.free) (hi : i ∈ G.ext.active) (z : Plane)
    (far : 13/10*l ≤ sepDist p (G.ext.layout.lift i) z) :
    ∃ k : Fin 6, sepDist p (G.ext.layout.lift (G.fans.back (i,k)).1) z + l/10 ≤
      sepDist p (G.ext.layout.lift i) z := by
  let x := G.ext.layout.lift i
  let d := sepDist p x z
  have dist : sepDist p (p.wrap z) (p.wrap x) = d := by rw [p.sep_wrap,p.sep_symm]
  obtain ⟨w,hw⟩ := p.sep_approx (dist.trans_lt (lt_add_of_pos_right d (by positivity : 0 < l/10)))
  let target := p.wrap z + p.shift w
  have low : 6/5*l ≤ ‖target-p.wrap x‖ := by
    have dx := (p.sep_le (p.wrap z) (p.wrap x) w)
    rw [dist,← add_sub_right_comm] at dx
    exact le_trans (by linarith only [hl] : 6/5*l ≤ 13/10*l) (far.trans dx)
  obtain ⟨k,hk⟩ := fan_descent (G.fans i) hl ((G.tol i).trans hq) target low
  obtain ⟨v,hv⟩ := G.active_step hl buf ok i hi k
  refine ⟨k,?_⟩
  have high : ‖target - p.wrap x‖ < d + l/10 := by rw [add_sub_right_comm]; exact hw
  have dn : sepDist p (G.ext.layout.lift (G.fans.back (i,k)).1) z ≤
      ‖target - (G.fans i).v k‖ := by
    rw [p.sep_symm,← p.sep_wrap,← p.sep_shift _ _ w v,← hv]
    exact p.sep_le_norm _ _
  change ‖target - _‖ + _ ≤ ‖target - p.wrap x‖ at hk
  change _ ≤ d
  linarith only [high,hk,dn]

lemma point_near_pin (hl : 0 < l) (hq : a.analytic ≤ 1/100)
    (buf : 2 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed + b.free) (phys : Bool) (u : b.Space)
    (i : Fin b.free) (j : Fin b.fixed) {D : ℝ} (near : sepDist p (y i) (b.pin j) < D) :
    ‖u i‖^2 ≤ (1+10*D/l)*G.nearEnergy phys u (y i) (2*D) := by
  let d := fun m => sepDist p (G.ext.layout.lift m) (b.pin j)
  let X := fun m => ‖G.lift u m‖
  let E := G.outgoing phys u
  have hn m : 0 ≤ E m := G.outgoing_nn _ _ _
  have step (m) (hm : X m ≠ 0) : X m^2 ≤ E m ∨
      ∃ n, d n + l/10 ≤ d m ∧ (X m-X n)^2 ≤ E m := by
    have active : m ∈ G.ext.active := by
      by_contra no
      exact hm (by rw [show X m = ‖G.lift u m‖ from rfl,G.at_pin u m no,norm_zero])
    rcases lt_or_ge (d m) (13/10*l) with h|h
    · obtain ⟨k,pin⟩ := G.pin_hit hl buf ok card m active j h
      have charge := G.outgoing_edge phys u m k
      rw [G.at_pin _ _ pin,norm_zero,sub_zero] at charge
      exact Or.inl charge
    obtain ⟨k,progress⟩ := G.step_towards hl hq buf ok m active _ h
    exact Or.inr ⟨_,progress,G.outgoing_edge phys u m k⟩
  have h := descent_bound (d := d) (X := X) (fun _ => p.sep_nonneg _ _) hn
    (by positivity : 0 < l/10) step (G.ext.map i)
  have eq : X (G.ext.map i) = ‖u i‖ := by unfold X; rw [G.at_map]
  have root : d (G.ext.map i) = sepDist p (y i) (b.pin j) := by unfold d; rw [G.ext.positions]
  rw [eq,root] at h
  apply h.trans
  have coeff : sepDist p (y i) (b.pin j)/(l/10) ≤ 10*D/l := by
    rw [show (10:ℝ)*D/l = D/(l/10) by ring]
    exact div_le_div_of_nonneg_right near.le (by positivity)
  refine mul_le_mul (add_le_add le_rfl coeff) (sum_le_sum fun m _ => ?_)
    (sum_nonneg fun m _ => by split; exact hn m; exact le_rfl)
    (by have := (p.sep_nonneg _ _).trans_lt near; positivity)
  split
  next inside =>
    have close : sepDist p (G.ext.layout.lift m) (y i) < 2*D := by
      apply lt_of_le_of_lt (p.sep_triangle _ (b.pin j) _)
      rw [p.sep_symm (b.pin j),two_mul]
      exact add_lt_add (inside.trans_lt near) near
    rw [ite_eq_left close]
  split
  · exact hn m
  exact le_rfl

lemma shallow_values (hl : 0 < l) (hq : a.analytic ≤ 1/100)
    (buf : 2 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed + b.free)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (phys : Bool) (u : b.Space)
    {D : ℝ} (hd : 0 ≤ D) :
    (∑ i ∈ shallow p b y D, ‖u i‖^2) ≤
      (1+10*D/l)*((16*(2*D)/l+5)^2 * (2*G.gradient phys u)) := by
  have c := G.local_gradient_sum phys u hl hq card (by positivity : 0 ≤ 2*D)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left c (by positivity))
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
  · intro i hi
    obtain ⟨z,hz,near⟩ := (mem_filter.mp hi).2
    rw [fixed] at hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    have eq : sepDist p (y i) (p.wrap (b.pin j)) = sepDist p (y i) (b.pin j) := by
      rw [← p.sep_wrap (y i) (b.pin j)]
      obtain ⟨v,he⟩ := (p.wrap_spec (y i)).2
      conv_lhs => rw [he]
      simpa only [p.shift_zero,add_zero] using p.sep_shift (p.wrap (y i)) (p.wrap (b.pin j)) v 0
    rw [eq] at near
    exact G.point_near_pin hl hq buf ok card phys u i j near
  exact fun i _ _ => mul_nonneg (by positivity) (G.nearEnergy_nn _ _ _ _)

end Orient.Vib.Pinned.Net
