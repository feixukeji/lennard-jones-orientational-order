import Order.ErrorScale
import Order.ProfileEnds
import Order.MixContrast
import Order.WeightRow

noncomputable section
open LJ LJ.Local Set Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def speed (B : ℝ) : Prop :=
  1 ≤ B ∧ ∀ t ∈ Ioo (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, 2*|u-t| ≤ min t (1-t) →
    |part u-part t| * min t (1-t) ≤ B*min (part t) (1-part t)*|u-t| ∧
    |part u-part t|^2 ≤ B*(part t*(1-part t))*chi u*|u-t|^2

variable {B : ℝ} {a : Params} {j n : ℕ} {both : Bool} {X Y : Patch}

def stripCost (B : ℝ) (a : Params) (j n : ℕ) (both : Bool) (i : Index a j) (X Y : Patch) :=
  4096*B/(width (a.R j) (n+1):ℝ)^2 * stripRow a j n both i X Y

lemma motion_identity (t : ℝ) (x y z : MatrixSpace) (cost δ ε : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) (eq : z = part t • x+(1-part t) • y)
    (c : 0 ≤ cost) (h : ‖y‖ < 1) : Alternative x y z δ ε cost := by
  rcases ht.1.eq_or_lt with l|l
  · left; rw [eq,← l,show part 0 = 1 by norm_num [part,sigma,theta,denom]]
    simp
  rcases ht.2.eq_or_lt with r|r
  · right; left
    rw [eq,r,show part 1 = 0 by norm_num [part,sigma,theta,denom]]
    simp
  have p := part_open (show t ∈ Ioo (0:ℝ) 1 from ⟨l,r⟩)
  refine Or.inr (Or.inr (Or.inr ⟨part t,1-part t,p.1,sub_pos.mpr p.2,by ring,?_⟩))
  dsimp only
  rw [eq,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div]
  exact ⟨mul_pos (lt_min p.1 (sub_pos.mpr p.2))
    (div_pos (sub_pos.mpr h) (by norm_num)),c⟩

lemma interior_argument (hb : 0 < a.b) (ht : 0 < a.β)
    (pr : speed B) (rs : RefillScale a) (num : Numeric a) (sc : stripScale a B)
    (hw : 0 < width (a.R j) (n+1)) (hk : n+1 ≤ last a j)
    (i : Index a j)
    (margin : clearance (a.R j) < 1-‖argument a j i Y‖)
    (pos : ∀ v ∈ supplied (a.R j) true false, ‖X v-Y v‖ ≤ 2*size a j)
    (inner : let t := coord (a.R j) (n+1) both ((indices a j).get i).root
      shoulder (a.R j) (n+1) < min t (1-t)) :
    Alternative (argument a j i X) (argument a j i Y)
      (argument a j i (exchange (a.R j) (n+1) both X Y)) (1/a.R j) (endTolerance (a.R j))
      (stripCost B a j n both i X Y) := by
  let R := a.R j
  let w := (width R (n+1):ℝ)
  let q := (indices a j).get i
  let s : ℕ := 2^q.level
  let g := coord R (n+1) both
  let t := g q.root
  have wp : 0 < w := Nat.cast_pos.mpr hw
  have bp := zero_lt_one.trans_le pr.1
  obtain ⟨big,budget,power⟩ := sc.2 j
  have step : (s:ℝ) ≤ root8 R^6 := scale_root8 rs num (index_spec i).2.2.1
  have hs : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s from one_le_pow₀ (by decide))
  have cut := (close_shoulder big step hw (power _ hk hw)).2
  have tiny : 0 < shoulder R (n+1) := div_pos (pow_pos (by linarith : 0 < root8 R) _) wp
  have tm : t ∈ Ioo (0:ℝ) 1 := ⟨tiny.trans (inner.trans_le (min_le_left _ _)),
    sub_pos.mp (tiny.trans (inner.trans_le (min_le_right _ _)))⟩
  have open' := part_open tm
  have left := open'.1
  have right := sub_pos.mpr open'.2
  have m := lt_min left right
  obtain ⟨u,hu,err⟩ := mixing_error hb ht i X Y _ _ (mix_part R (n+1) both X Y) (part t)
  let v := q.root+u
  have distance : |g v-t| ≤ 4*(s:ℝ)/w := coord_shift hw hu
  have close : 2*|g v-t| < min t (1-t) :=
    (mul_le_mul_of_nonneg_left distance (by norm_num : (0:ℝ) ≤ 2)).trans_lt (cut.trans_lt inner)
  have vm : g v ∈ Ioo (0:ℝ) 1 := by
    obtain ⟨lo,hi⟩ := abs_le.mp (le_refl |g v-t|)
    exact ⟨by linarith only [close.trans_le (min_le_left _ _),lo,tm.1],
      by linarith only [close.trans_le (min_le_right _ _),hi,tm.2]⟩
  have vs : v ∈ strips R (n+1) both := coord_inside hw vm
  have vp := pos v (Finset.mem_filter.mp (strips_in both vs)).1
  obtain ⟨ratio,square⟩ := pr.2 t tm (g v) ⟨vm.1.le,vm.2.le⟩ close.le
  have relative : |part (g v)-part t| * (root8 R^7/w) ≤
      B*min (part t) (1-part t)*(4*(s:ℝ)/w) :=
    (mul_le_mul_of_nonneg_left inner.le (abs_nonneg _)).trans
      (ratio.trans (mul_le_mul_of_nonneg_left distance (mul_nonneg bp.le m.le)))
  refine Or.inr (Or.inr (Or.inr ⟨part t,1-part t,left,right,by ring,?_⟩))
  dsimp only
  refine ⟨?_,?_⟩
  · refine (inner_error hb ht hs step big pr.1 budget vp err wp m relative).trans_le ?_
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      ((clearance_low (rs.one num j)).2.trans margin.le) (by norm_num)) m.le
  have cp := chi_pos vm
  refine row_error hb ht sc.1 pr.1 wp hs (norm_nonneg _) (mul_pos left right) cp.le
    err (square.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) distance 2)
      (by positivity))) (row_point i X Y u hu vs)

end Orient.Swap.Str
