import Order.MiddleLoad
import Orient.Swap.Str.Price

noncomputable section
open LJ LJ.Local Set Real Filter
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def wallFactor (K : ℝ) (a : Params) (n : ℕ) :=
  (16*K+1)*(80*a.Nstar:ℝ)*(1+(↑(n+1:ℕ):ℝ))^2

theorem wall_factor {K : ℝ} (hk : 0 < K) {a : Params} {j n : ℕ} {both : Bool}
    (hm : 0 < mesh a (a.R j) (n+1)) {y : Patch}
    (test : (∑ v ∈ Concrete.square (a.M j), stripLoad a j y v ^ 4) ≤ K*(a.R j:ℝ)^2) :
    16*(∑ v ∈ strips (a.R j) (n+1) both, stripLoad a j y v ^ 4) ≤
      (mesh a (a.R j) (n+1):ℝ)^2*(wallFactor K a n)^4 := by
  have sub : strips (a.R j) (n+1) both ⊆ Concrete.square (a.M j) :=
    fun _ hv => (Finset.mem_filter.mp (Finset.mem_filter.mp (strips_in both hv)).1).1
  have total := (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := fun v => stripLoad a j y v ^ 4) (fun _ _ _ => Even.pow_nonneg (by decide : Even 4) _)).trans test
  have np : 0 < a.Nstar := Nat.pos_of_ne_zero fun e => by simp [mesh, e] at hm
  have hn : 1 ≤ (a.Nstar:ℝ) := by exact_mod_cast np
  let N := 80*(a.Nstar:ℝ)
  let t := 1+(↑(n+1:ℕ):ℝ)
  let m := (mesh a (a.R j) (n+1):ℝ)
  have size : (a.R j:ℝ) ≤ N*t^4*m := (mesh_bounds hm).1
  have kn : 16*K ≤ (16*K+1)^4 :=
    (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by linarith only [hk]) (by decide))
  have nn : N^2 ≤ N^4 := pow_le_pow_right₀ (by unfold N; linarith only [hn]) (by decide)
  calc
    _ ≤ 16*(K*(a.R j:ℝ)^2) := mul_le_mul_of_nonneg_left total (by norm_num)
    _ ≤ 16*(K*(N*t^4*m)^2) := by gcongr
    _ = 16*K*N^2*(m^2*t^8) := by ring
    _ ≤ (16*K+1)^4*N^4*(m^2*t^8) :=
      mul_le_mul_of_nonneg_right (mul_le_mul kn nn (sq_nonneg _) (by positivity)) (by positivity)
    _ = m^2*((16*K+1)*N*t^2)^4 := by ring

theorem wall_allowance (w : Window) {c K F B : ℝ} (hc : 0 < c) (hk : 0 < K)
    (hf : 0 < F) (hb : 0 < B) :
    ∀ᶠ a in table w, ∀ n : ℕ, F+B*wallFactor K a n ≤
      c/6416*(a.Nstar:ℝ)^2*(1+(↑(n+1:ℕ):ℝ))^2 := by
  let A := F+B*(16*K+1)*80
  have pos : 0 < A := by unfold A; positivity
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 12 < 26) (1+A/(c/6416))] with h large
  let N := (⌈h 12⌉₊:ℝ)
  have bound : 1+A/(c/6416) ≤ N := large.le.trans (Nat.le_ceil _)
  have hn : 1 ≤ N := (le_add_of_nonneg_right (by positivity)).trans bound
  have pay : A ≤ c/6416*N :=
    (div_le_iff₀' (by positivity)).mp ((le_add_of_nonneg_left zero_le_one).trans bound)
  refine .of_forall fun _ _ _ n => ?_
  let t := 1+(↑(n+1:ℕ):ℝ)
  have one : 1 ≤ N*t^2 := one_le_mul_of_one_le_of_one_le hn
    (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  change F+B*((16*K+1)*(80*N)*t^2) ≤ c/6416*N^2*t^2
  calc
    _ ≤ A*(N*t^2) := by
      unfold A
      linarith only [le_mul_of_one_le_right hf.le one]
    _ ≤ c/6416*N*(N*t^2) := mul_le_mul_of_nonneg_right pay (zero_le_one.trans one)
    _ = _ := by ring

end Orient.Swap.Str
