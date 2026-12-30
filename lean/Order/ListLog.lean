import Order.PatchGraph
import Order.PatchLog
import Order.PhysicalListsLog
import Order.LogPoint

/-! The logarithmic list inequality in Appendix A. The endpoint can be
selected separately at every root after the displacement is known. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete Wedge

def listWidth (T : ℝ) := ⌊6/5*T⌋₊
def listLog (T : ℝ) := 1+log (1+4*T)

lemma width_le {T : ℝ} (ht : 0 ≤ T) : (listWidth T:ℝ) ≤ 6/5*T :=
  Nat.floor_le (by positivity)

lemma list_distance {T : ℝ} {v : Lattice} (hv : v ∈ insert 0 (offsets T)) :
    hex v ≤ listWidth T := by
  rcases mem_insert.mp hv with rfl|h
  · exact Nat.zero_le _
  exact Nat.le_floor ((route_length v).trans
    (mul_le_mul_of_nonneg_left ((offsets_iff _ _).mp h).2 (by norm_num)))

lemma listLog_ge {T : ℝ} (ht : 0 ≤ T) : 1 ≤ listLog T :=
  le_add_of_nonneg_right (log_nonneg (le_add_of_nonneg_right (by positivity)))

lemma log_count {T : ℝ} (ht : 0 ≤ T) :
    ((insert 0 (offsets T)).card:ℝ) ≤ exp (2*listLog T) := by
  have subset : insert 0 (offsets T) ⊆ ball (listWidth T) :=
    fun _ hv => Rec.Fibre.in_ball.mpr (list_distance hv)
  refine ((Nat.cast_le.mpr (card_le_card subset)).trans (ball_card _)).trans ?_
  rw [two_mul (listLog T),exp_add,← pow_two]
  apply pow_le_pow_left₀ (by positivity)
  refine le_trans (by linarith only [width_le ht,ht] : 2*(listWidth T:ℝ)+1 ≤ 1+4*T) ?_
  rw [← log_le_iff_le_exp (by positivity)]
  exact le_add_of_nonneg_left zero_le_one

namespace Net
variable {b : Record} {p : Period} {y : b.Space} {l q T B : ℝ} (G : Net b p y l q)

lemma core_room (hl : 0 < l) (hq : q ≤ 1/100) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    (hb : 5 ≤ B) {k : ℕ} {s : G.Sites} (m : s ∈ G.core B k) :
    G.chartAt s (3*listWidth (B*2^k)+1) := by
  let T := B*2^k
  have size : 5 ≤ T := hb.trans
    (le_mul_of_one_le_right (by linarith : 0 ≤ B) (one_le_pow₀ (by norm_num)))
  apply G.chart_of_room hl hq tc fixed pin (r := 4*T) (by linarith only [size])
  · push_cast
    linarith only [size,width_le (by linarith only [size] : 0 ≤ T)]
  obtain ⟨i,hi,e⟩ := mem_image.mp (mem_product.mp m).1
  intro z hz
  rw [← e,G.ext.positions,show 50*(4*T)*l = listDepth B l * 2^k by unfold T listDepth; ring]
  exact le_of_not_gt fun small => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,z,hz,small⟩)

lemma local_log (phys : Bool) (u : b.Space) (s : G.Sites) (ht : 0 ≤ T)
    {v : Lattice} (hv : v ∈ insert 0 (offsets T)) :
    ‖G.diff phys u s v‖^2 ≤
      32*listLog T * patchEnergy (G.diff phys u s) (3*listWidth T) := by
  have h := patch_log (G.diff phys u s) (list_distance hv)
  rw [G.diff_zero,sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (log_le_log (by positivity) ?_))
      (by norm_num)) (patchEnergy_nn ..))
  linarith only [width_le ht,ht]

lemma single_log (phys : Bool) (u : b.Space) (s : G.Sites) (ht : 0 ≤ T)
    (chart : G.chartAt s (3*listWidth T+1))
    {v : Lattice} (hv : v ∈ insert 0 (offsets T)) :
    ‖G.diff phys u s v‖^2 ≤ 384*listLog T * G.gradient phys u := by
  have h := zero_le_one.trans (listLog_ge ht)
  exact (G.local_log phys u s ht hv).trans
    ((mul_le_mul_of_nonneg_left (G.single_patchEnergy phys u chart) (by positivity)).trans_eq
      (by ring))

theorem lists_log (phys : Bool) (u : b.Space) (I : Finset G.Sites) (ht : 0 ≤ T)
    (flat : ∀ s ∈ I, FlatAt G.frame (3*listWidth T+1) s)
    (v : G.Sites → Lattice) (near : ∀ s ∈ I, v s ∈ insert 0 (offsets T)) :
    (∑ s ∈ I, ‖G.diff phys u s (v s)‖^2) ≤
      384*listLog T * (1+8*T)^2 * G.gradient phys u := by
  have c := zero_le_one.trans (listLog_ge ht)
  have count : ((ball (3*listWidth T)).card:ℝ) ≤ (1+8*T)^2 := by
    refine (ball_card _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    push_cast
    linarith only [width_le ht,ht]
  refine (sum_le_sum fun s hs => G.local_log phys u s ht (near _ hs)).trans ?_
  rw [← mul_sum]
  have cap := (G.sum_patchEnergy phys u I _ flat).trans
    (mul_le_mul_of_nonneg_right count (mul_nonneg (by norm_num) (G.gradient_nn _ _)))
  exact (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 32*listLog T)).trans_eq (by ring)

end Net
end Orient.Vib.Pinned
