import Order.PhysicalLog

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned
open Concrete

def pointConstant : ℝ := 8*12*(53^2*261^2)*(41^2*800)

lemma pointConstant_pos : 0 < pointConstant := by unfold pointConstant; positivity

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {a : Params}

lemma depth_pin (hl : 0 < l) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (x : Plane) :
    ∃ j, sepDist p (b.pin j) x = depth p b.K l x*l := by
  obtain ⟨z, hz, nearest⟩ := b.K.exists_min_image (sepDist p x) pin
  let : Nonempty ↥b.K := ⟨⟨z, hz⟩⟩
  have eq : sepDist p x z = depth p b.K l x*l := by
    rw [depth, div_mul_cancel₀ _ hl.ne']
    exact le_antisymm (le_ciInf fun u => nearest u.val u.property)
      (ciInf_le (Finite.bddBelow_range _) (⟨z, hz⟩ : ↥b.K))
  rw [fixed] at hz
  obtain ⟨j, _, hj⟩ := mem_image.mp hz
  refine ⟨j, ?_⟩
  rw [← eq, p.sep_symm (b.pin j) x, ← p.sep_wrap x z, ← hj,
    p.wrap_eq (p.wrap_spec _).1, p.sep_wrap]

theorem Net.log_point (G : Net b p y l a.analytic)
    (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (phys : Bool) (u : b.Space) (i : Fin b.free) :
    ‖u i‖^2 ≤ pointConstant * (1+log (1+depth p b.K l (y i))) * G.gradient phys u := by
  let D := depth p b.K l (y i)
  obtain ⟨j, dist⟩ := depth_pin hl pin fixed (y i)
  have hd : 0 ≤ D := nonneg_of_mul_nonneg_left ((p.sep_nonneg _ _).trans_eq dist) hl
  have costs : localSum p y (G.localCost phys u) (y i) ((3*D+5)*l) ≤
      41^2*800*G.gradient phys u := by
    refine le_trans ?_ (G.local_total phys u)
    unfold localSum
    refine sum_le_sum fun k _ => ?_
    split
    · exact le_rfl
    exact G.localCost_nn phys u k
  have factor : meshFactor D * (41^2*800) ≤ pointConstant * (1+log (1+D)) := by
    unfold meshFactor pointConstant
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),
      Real.log_nonneg (le_add_of_nonneg_right hd : 1 ≤ 1+D)]
  refine (G.pin_log hl low hq tc buf ok card phys u i j dist.le).trans
    ((mul_le_mul_of_nonneg_left costs (zero_le_one.trans (meshFactor_one hd))).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right factor (G.gradient_nn phys u)

end Orient.Vib.Pinned
