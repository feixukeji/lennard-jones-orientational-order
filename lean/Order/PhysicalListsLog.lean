import Order.PhysicalLog
import Order.WedgeOverlap

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l D : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

theorem physical_lists_log (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free)
    (hd : 0 ≤ D) (u : b.Space) (I : Finset (Fin b.free)) (j : Fin b.free → b.Label)
    (near : ∀ i ∈ I, sepDist p (b.pos y (j i)) (y i) ≤ D*l) :
    (∑ i ∈ I, ‖value b u (j i)-u i‖^2) ≤
      meshFactor D * (48*D+85)^2 * (41^2*800*G.gradient true u) := by
  have total := G.sum_localCost hl hq card true u (by positivity : 0 ≤ (3*D+5)*l)
  have radius : 16*((3*D+5)*l)/l+5 = 48*D+85 := by
    rw [← mul_assoc,mul_div_cancel_right₀ _ hl.ne']
    ring
  rw [radius] at total
  refine (sum_le_sum fun i hi =>
    G.physical_log hl low hq tc buf ok card u i (j i) (near i hi)).trans ?_
  rw [← mul_sum,mul_assoc (meshFactor D)]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (meshFactor_one hd))
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (fun _ _ _ => localSum_nn (G.localCost_nn true u) _)).trans total

theorem shallow_log (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (hd : 0 ≤ D) (phys : Bool) (u : b.Space) :
    (∑ i ∈ shallow p b y (D*l), ‖u i‖^2) ≤
      meshFactor D * (48*D+85)^2 * (41^2*800*G.gradient phys u) := by
  have total := G.sum_localCost hl hq card phys u (by positivity : 0 ≤ (3*D+5)*l)
  have radius : 16*((3*D+5)*l)/l+5 = 48*D+85 := by
    rw [← mul_assoc,mul_div_cancel_right₀ _ hl.ne']
    ring
  rw [radius] at total
  have point (i) (hi : i ∈ shallow p b y (D*l)) :
      ‖u i‖^2 ≤ meshFactor D * localSum p y (G.localCost phys u) (y i) ((3*D+5)*l) := by
    obtain ⟨z,hz,near⟩ := (mem_filter.mp hi).2
    rw [fixed] at hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    rw [← p.sep_wrap,p.wrap_eq (p.wrap_spec _).1,p.sep_wrap,p.sep_symm] at near
    exact G.pin_log hl low hq tc buf ok card phys u i j near.le
  refine (sum_le_sum point).trans ?_
  rw [← mul_sum,mul_assoc (meshFactor D)]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (meshFactor_one hd))
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => localSum_nn (G.localCost_nn phys u) _)).trans total

end Orient.Vib.Pinned.Net
