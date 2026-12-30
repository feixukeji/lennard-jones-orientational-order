import Order.MotionPressure

/-! A tight frame of signed directions in the physical quadratic
form. The fourth moment controls a maximum over a list with a loss
of at most the square root of the number of entries. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned

abbrev Signs (n : ℕ) := Fin n → Bool

variable {n d : ℕ}

def signValue (s : Signs n) (i : Fin n) : ℝ := if s i then 1 else -1

def signDot (s : Signs n) (x : Fin n → ℝ) := ∑ i, signValue s i * x i

def signFlip (i : Fin n) : Equiv.Perm (Signs n) where
  toFun s j := if j = i then !(s j) else s j
  invFun s j := if j = i then !(s j) else s j
  left_inv s := by funext j; by_cases e : j = i <;> simp [e]
  right_inv s := by funext j; by_cases e : j = i <;> simp [e]

lemma sign_sq (s : Signs n) (i : Fin n) : signValue s i ^ 2 = 1 := by
  unfold signValue
  split <;> norm_num

lemma flip_value (s : Signs n) (i : Fin n) : signValue (signFlip i s) i = -signValue s i := by
  cases e : s i <;> simp [signFlip, signValue,e]

lemma flip_dot (s : Signs n) (i : Fin n) (x : Fin n → ℝ) :
    signDot (signFlip i s) x = signDot s x - 2*signValue s i*x i := by
  rw [signDot,signDot,← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun j =>
    signValue s j * x j) (mem_univ i),flip_value]
  have eq : ∀ j ∈ univ.erase i, signValue (signFlip i s) j = signValue s j :=
    fun j hj => by simp [signValue,signFlip,(mem_erase.mp hj).1]
  rw [sum_congr rfl (fun j hj => congrArg (· * x j) (eq j hj))]
  ring

lemma sign_second (x : Fin n → ℝ) :
    (∑ s : Signs n, signDot s x ^ 2) = (Fintype.card (Signs n):ℝ) * ∑ i, x i^2 := by
  have step (i : Fin n) : (∑ s : Signs n, signValue s i * signDot s x) =
      (Fintype.card (Signs n):ℝ)*x i := by
    have e := Equiv.sum_comp (signFlip i) (fun s => signValue s i * signDot s x)
    have p (s : Signs n) : signValue (signFlip i s) i * signDot (signFlip i s) x =
        2*x i - signValue s i * signDot s x := by
      rw [flip_value,flip_dot]
      linear_combination 2*x i * sign_sq s i
    simp only [p,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at e
    linarith only [e]
  have each (s : Signs n) : signDot s x ^ 2 =
      ∑ i, (signValue s i * signDot s x) * x i := by
    simp_rw [mul_right_comm (signValue s _ ) (signDot s x)]
    rw [← sum_mul,pow_two]
    rfl
  simp_rw [each]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun i _ => by rw [← sum_mul,step,pow_two,mul_assoc]

def signDir (E : Vec d ≃ₗ[ℝ] Vec n) (s : Signs n) :=
  ∑ i, signValue s i • testDir E i

def signCoord (E : Vec d ≃ₗ[ℝ] Vec n) (s : Signs n) : Vec d →L[ℝ] ℝ :=
  ∑ i, signValue s i • testCoord E i

end Orient.Vib.Pinned
