import Orient.Swap.Loc.DiscData

noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {j : ℕ} {l : ℕ → ℝ} {p : Period} {ν : Channel} {B : Cloud}
  {F Y : Patch} {v : Lattice}

lemma taper_step (R : ℕ) (v : Lattice) (k : Fin 6) :
    |taper R (v+eu k) - taper R v| ≤ 32/(R:ℝ) := by
  have b (x) : |depth R x| ≤ 1 := by rw [abs_of_nonneg (depth_bounds ..).1]; exact (depth_bounds ..).2
  have e : hex (eu k) ≤ 4*1 := by rw [Rigid.hex_one.mpr ⟨k,rfl⟩]; decide
  rw [taper,taper,sub_sub_sub_cancel_left,abs_sub_comm]
  refine (abs_pow_sub_pow_le _ _ 8).trans ?_
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity)
    (max_le (b _) (b _)))).trans ?_
  exact (mul_le_mul_of_nonneg_right (depth_move v e) (by positivity)).trans_eq (by push_cast; ring)

def EdgeControl (a : Params) (j : ℕ) (l : ℕ → ℝ) (p : Period) (ν : Channel) (Y : Patch) :=
  let D := Y - fitted a j l p ν
  ∀ v, rad v ≤ 6*a.R j → ∀ k, rad (v+eu k) ≤ 6*a.R j →
    ‖D (v+eu k)-D v‖ ≤ l j*a.τ/1000

namespace Source
variable (h : Source a j l p ν B F)
include h

lemma old_edge (lo : 2*a.R j ≤ rad v) (hi : rad v ≤ 6*a.R j) (k : Fin 6) :
    let D := F - fitted a j l p ν
    ‖D (v+eu k)-D v‖ ≤ l j*a.τ/4000 := by
  intro D
  have r := h.size.big
  have near (i) : v+eu i ∈ patch (a.R j) true := by
    have := spoke_rad v i
    exact in_patch (by omega) (by omega)
  have mem : (v,k) ∈ faces (patch (a.R j) true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨in_patch (v := v) (by omega) (by omega),
      Finset.mem_univ _⟩,near _,near _⟩
  have u := Finset.prod_ne_zero_iff.mp
    (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h.reg))) _ mem
  dsimp only at u
  split at u
  · rw [norm_sub_rev]
    exact (cap_support h.size.cp u).trans h.size.tight
  next e => exact (e ⟨v,by simp,by omega,by omega⟩).elim

lemma fill_edge (hv : rad v ≤ 6*a.R j) (k : Fin 6) (hw : rad (v+eu k) ≤ 6*a.R j) :
    let T := fitted a j l p ν
    let Z := fillPatch (a.R j) T F
    ‖(Z-T) (v+eu k)-(Z-T) v‖ ≤ l j*a.τ/4000 + 64*root8 (a.R j)/a.R j := by
  intro T Z
  let w := v+eu k
  let D := F-T
  let c := taper (a.R j)
  have p := h.size.pos
  have t := h.size.τ.τ.1
  have r := h.size.big
  have eq (v) : (Z-T) v = c v • D v := add_sub_cancel_left (T v) (c v • D v)
  rw [eq,eq]
  by_cases low : 2*a.R j ≤ rad v
  · have mem : w ∈ patch (a.R j) true := by
      have := spoke_rad v k
      unfold w
      exact in_patch (by omega) (by omega)
    have b : |c v| ≤ 1 := by
      have g := depth_bounds (a.R j) v
      rw [show c v = 1-depth (a.R j) v^8 from rfl,
        abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ g.1 g.2))]
      exact sub_le_self _ (by positivity)
    change ‖c w • D w-c v • D v‖ ≤ _
    rw [show c w • D w-c v • D v = c v • (D w-D v) + (c w-c v) • D w by module]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) b).trans (h.old_edge low hv k)
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (taper_step _ _ _) (h.close mem) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  have e := spoke_rad v k
  unfold c
  rw [taper_zero h.rp (by omega : rad (v+eu k) ≤ 3*a.R j),
    taper_zero h.rp (by omega : rad v ≤ 3*a.R j),zero_smul,zero_smul,sub_self,norm_zero]
  unfold root8
  positivity

lemma edges (pert : Perturbed a j l p ν F Y) : EdgeControl a j l p ν Y := by
  intro v hv k hw
  let T := fitted a j l p ν
  let D := Y-T
  let Z := fillPatch (a.R j) T F
  let w := v+eu k
  have e : D w-D v = ((Z-T) w-(Z-T) v)+((Y w-Z w)-(Y v-Z v)) := by
    change (Y w-T w)-(Y v-T v) = ((Z w-T w)-(Z v-T v))+_
    abel
  change ‖D w-D v‖ ≤ _
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (h.fill_edge hv k hw)
    ((norm_sub_le ..).trans (add_le_add (pert.2 w) (pert.2 v)))).trans ?_)
  have rp : 0 < (a.R j:ℝ) := Nat.cast_pos.mpr h.rp
  have b : 1/(a.R j:ℝ)^2 ≤ root8 (a.R j)/a.R j :=
    div_le_div₀ (zero_le_one.trans h.root) h.root rp (le_self_pow₀ h.one (by decide))
  have u : root8 (a.R j)/a.R j ≤ l j*a.τ/1000000 :=
    (div_le_iff₀ rp).mpr (by linarith [h.size.tiny])
  rw [mul_div_assoc (64:ℝ)]
  linarith [mul_pos h.size.pos h.size.τ.τ.1]

lemma self_perturbed : Perturbed a j l p ν F (fillPatch (a.R j) (fitted a j l p ν) F) := by
  refine ⟨fun v hv => ?_,fun v => ?_⟩
  · rw [fillPatch,taper_one h.rp (by omega : 4*a.R j ≤ rad v),one_smul]; abel
  change ‖fillPatch _ (fitted a j l p ν) F v - fillPatch _ (fitted a j l p ν) F v‖ ≤ _
  rw [sub_self,norm_zero]
  positivity

end Source
end Orient.Swap
