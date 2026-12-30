import Order.StressPatch
import Order.AnglePatch
import Order.MovingOffset
import Order.RelativeAxes
import Order.ForceTrace

/-! The displacement and angle estimates for deep lists in Appendix C.
The first-column difference is summed at a fixed endpoint inside the
patch energy. Only then do we take a maximum over endpoints. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Wedge

variable {b : Record} {p : Period} {y : b.Space} {l q B : ℝ} (G : Net b p y l q)
    {N : ℕ} {I : Finset G.Sites}

def rotationCost (a : G.Angles) := 12*spokeError G.fans a + 576*G.totalTwist a

lemma rotationCost_nn (a : G.Angles) : 0 ≤ G.rotationCost a := by
  rw [rotationCost,← G.fans.mismatch_sum]
  exact add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg (by norm_num) (G.totalTwist_nn a))

lemma sum_chartError (hl : 0 < l) (hi : l ≤ 1) (pin : b.K.Nonempty) (a : G.Angles)
    (chart : ∀ s ∈ I, G.chartAt s (N+1)) (deep : ∀ s ∈ I, 4*N ≤ G.distance s) :
    (∑ s ∈ I, patchEnergy (G.chartError a s) N) ≤
      (ball N).card * (6*(2*spokeError G.fans a + 32*G.totalTwist a)) := by
  refine patch_sum _ fun v hv i => ?_
  let e := (move G.frame v).trans (adjust G.ext.layout i)
  have mismatch : (∑ s ∈ I, G.fans.mismatch a (e s)^2) ≤ spokeError G.fans a := by
    rw [← G.fans.mismatch_sum]
    exact sum_le_sum_of_injOn e e.injective.injOn (subset_univ _) (fun _ _ => le_rfl)
      (fun _ _ _ => sq_nonneg _)
  have twist := weighted_endpoint (G.columnsAt a) G.distance (G.totalTwist_nn a)
    (fun _ hv i => G.weighted_step hl pin a chart deep hv i) deep hv
  refine (sum_le_sum (fun s hs => G.error_step hl hi a (chart s hs) hv i)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left mismatch (by norm_num))
    (mul_le_mul_of_nonneg_left twist (by norm_num))

theorem sum_patchBill (hl : 0 < l) (hi : l ≤ 1) (pin : b.K.Nonempty) (a : G.Angles)
    (chart : ∀ s ∈ I, G.chartAt s (3*N+1)) (deep : ∀ s ∈ I, 12*N ≤ G.distance s) :
    (∑ s ∈ I, G.patchBill a s N) ≤
      patchFactor N * (ball (3*N)).card * G.rotationCost a := by
  have hd (s) (hs : s ∈ I) : 4*((3*N:ℕ):ℝ) ≤ G.distance s := by
    push_cast
    linarith only [deep s hs]
  have offset := G.sum_chartError hl hi pin a chart hd
  have angle := G.angle_patch hl pin a chart hd
  unfold patchBill
  rw [← mul_sum,sum_add_distrib,← mul_sum,mul_assoc (patchFactor N)]
  refine mul_le_mul_of_nonneg_left ?_ (patchFactor_pos _).le
  unfold rotationCost
  linarith only [offset,angle]

lemma core_depth (hl : 0 < l) (pin : b.K.Nonempty) (hb : 5 ≤ B)
    {k : ℕ} {s : G.Sites} (hs : s ∈ G.core B k) :
    12*(listWidth (B*2^k):ℝ) ≤ G.distance s := by
  obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_product.mp hs).1
  have : Nonempty ↥b.K := ⟨⟨pin.choose,pin.choose_spec⟩⟩
  rw [distance,← eq,G.ext.positions,depth,le_div_iff₀ hl]
  refine le_ciInf fun z => ?_
  have away : listDepth B l * 2^k ≤ sepDist p (y i) z.val := le_of_not_gt fun h =>
    mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,z.val,z.property,h⟩)
  have bp : 0 < B := by linarith
  unfold listDepth at away
  linarith only [away,mul_le_mul_of_nonneg_right (width_le (by positivity : 0 ≤ B*2^k)) hl.le,
    show 0 ≤ B*l*2^k by positivity]

theorem dynamic_offset (hl : 0 < l) (hi : l ≤ 1) (hq : q ≤ 1/100)
    (tc : TightCoverage q) (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (pin : b.K.Nonempty) (hb : 5 ≤ B) (a : G.Angles) (k : ℕ) :
    let T := B*2^k
    (∑ s ∈ G.core B k, G.patchBill a s (listWidth T)) ≤
      32*listLog T * (1+8*T)^2 * G.rotationCost a := by
  intro T
  have bp : 0 < B := by linarith
  have ht : 0 ≤ T := by unfold T; positivity
  have count : ((ball (3*listWidth T)).card:ℝ) ≤ (1+8*T)^2 := by
    refine (ball_card _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    push_cast
    linarith only [width_le ht,ht]
  have log : patchFactor (listWidth T) ≤ 32*listLog T := by
    unfold patchFactor listLog
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (log_le_log (by positivity) ?_))
      (by norm_num)
    linarith only [width_le ht,ht]
  refine (G.sum_patchBill hl hi pin a (fun _ hs => G.core_room hl hq tc fixed pin hb hs)
    (fun _ hs => G.core_depth hl pin hb hs)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul log count (Nat.cast_nonneg _)
    ((patchFactor_pos _).le.trans log)) (G.rotationCost_nn a)

end Orient.Vib.Pinned.Net
