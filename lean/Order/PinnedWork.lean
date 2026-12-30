import Order.TriangleWork
import Order.WaveAllowance
import Order.LocalOrbit

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned
open Concrete

variable {ι : Type} [Fintype ι] {N : ℕ} {Z X : ι → Patch} {l s m n ε : ℝ}

def elastic (Z X : ι → Patch) (m n s : ℝ) :=
  (∑ v ∈ offsets s, form Z X m n v)/2

def kernel (X : ι → Patch) (s : ℝ) :=
  (∑ v ∈ offsets s, grad X v / ‖pt v‖^8)/2

lemma Consistent.mode_error (h : Consistent N Z X) (hl : 0 < l) (hs : 2*⌈2*s⌉₊ ≤ N)
    (perturb : ∀ i a b, hex a ≤ N → hex b ≤ N → 0 < ‖pt (b-a)‖ → ‖pt (b-a)‖ ≤ s →
      ∀ q, |spring (Z i b - Z i a) q m n - spring (triPoint l (b-a)) q m n| ≤
        ε/‖pt (b-a)‖^8*‖q‖^2) :
    |elastic Z X m n s - modeSum m n l s (orbit (grad X)) (polar X)| ≤ ε*kernel X s := by
  let G := fun v => grad X v / ‖pt v‖^8
  have even (v) (hv : hex v ≤ N) : G (-v) = G v := by
    simp only [G,h.grad_neg hv,pt_neg,norm_neg]
  rw [elastic,kernel,local_sum hs _ (fun _ h' => h.form_neg h' m n),
    local_sum hs G even,modeSum,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [shell,shell,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  let v := side k j
  change |orbit (cut s (form Z X m n)) v - (if ‖pt v‖ ≤ s then
    wave m n l ‖pt v‖ (polar X v) (orbit (grad X) v) else 0)| ≤ ε*orbit (cut s G) v
  rw [orbit_cut,orbit_cut]
  split
  swap
  · simp
  rename_i mem
  have hr : 0 < ‖pt v‖ := by
    have hk : 0 < (k:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (mem_range.mp hj)
    exact lt_of_le_of_ne (norm_nonneg _) (by
      intro e
      have b := side_lower k j
      change 3*(k:ℝ)^2 ≤ 4*‖pt v‖^2 at b
      rw [← e] at b
      nlinarith)
  have err (i a b) (ha : hex a ≤ N) (hb : hex b ≤ N) (e : ‖pt (b-a)‖ = ‖pt v‖) :=
    perturb i a b ha hb (e.symm ▸ hr) (e.symm ▸ mem)
  refine (h.polar_error (ε := ε/‖pt v‖^8) hl v (covered_hex hs mem) hr
    (fun i a b ha hb e q => by rw [← e]; exact err i a b ha hb e q)).trans_eq ?_
  simp only [G,orbit,norm_R]
  ring

end Orient.Vib.Pinned
