import Order.SignFourth

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned

variable {d n : ℕ} {K : ℝ}

lemma plane_signs (E : Vec d ≃ₗ[ℝ] Vec n) (L : Vec d →L[ℝ] Plane)
    (hk : 0 ≤ K) (dual : ∀ v, ‖L v‖^2 ≤ K*‖E v‖^2) :
    (∑ s : Signs n, ‖L (signDir E s)‖^4) ≤
      48*(Fintype.card (Signs n):ℝ)*K^2 := by
  have tr : (∑ i, ‖L (testDir E i)‖^2) ≤ 2*K := by
    simpa using trace_bound E L hk dual
  have coord (j : Fin 2) :
      (∑ s : Signs n, (L (signDir E s) j)^4) ≤
        12*(Fintype.card (Signs n):ℝ)*K^2 := by
    let x (i : Fin n) := L (testDir E i) j
    have bd : (∑ i, x i^2) ≤ 2*K :=
      le_trans (sum_le_sum fun i _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (L (testDir E i)) j) 2) tr
    have eq (s : Signs n) : L (signDir E s) j = signDot s x := by
      let f := (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).comp L
      change f (signDir E s) = _
      rw [signDir,map_sum]
      exact sum_congr rfl fun i _ => by rw [map_smul]; rfl
    simp_rw [eq]
    exact (sign_fourth x).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) bd 2)
      (by positivity : 0 ≤ 3*(Fintype.card (Signs n):ℝ))).trans_eq (by ring))
  have point (z : Plane) : ‖z‖^4 ≤ 2*((z 0)^4+(z 1)^4) := by
    rw [show 4=2*2 by decide, pow_mul, EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,sq_abs,pow_mul]
    linarith only [sq_nonneg ((z 0)^2-(z 1)^2)]
  refine (sum_le_sum (s := univ) fun s _ => point (L (signDir E s))).trans ?_
  rw [← mul_sum,sum_add_distrib]
  linarith only [coord 0,coord 1]

theorem sign_max {ι : Type} (E : Vec d ≃ₗ[ℝ] Vec n) (S : Finset ι)
    (L : ι → Vec d →L[ℝ] Plane) (hk : 0 ≤ K)
    (dual : ∀ i ∈ S, ∀ v, ‖L i v‖^2 ≤ K*‖E v‖^2)
    (pick : Signs n → ι) (mem : ∀ s, pick s ∈ S)
    {R : ℝ} (hr : 0 ≤ R) (count : (S.card:ℝ) ≤ R^2) :
    (∑ s, ‖L (pick s) (signDir E s)‖^2) ≤
      (Fintype.card (Signs n):ℝ)*(7*R*K) := by
  let x (s) := ‖L (pick s) (signDir E s)‖^2
  let N : ℝ := Fintype.card (Signs n)
  have np : 0 ≤ N := Nat.cast_nonneg _
  have sq : (∑ s, x s^2) ≤ R^2*(48*N*K^2) := by
    refine le_trans (b := ∑ s, ∑ i ∈ S, ‖L i (signDir E s)‖^4) ?_ ?_
    · refine sum_le_sum fun s _ => ?_
      unfold x
      rw [← pow_mul]
      exact single_le_sum (f := fun i => ‖L i (signDir E s)‖^4)
        (fun _ _ => by positivity) (mem s)
    rw [sum_comm]
    refine (sum_le_sum (fun i hi => plane_signs E (L i) hk (dual i hi))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right count (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Signs n)) (fun _ => (1:ℝ)) x
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at cs
  refine cs.trans ((mul_le_mul_of_nonneg_left sq np).trans ?_)
  change N * (R^2*(48*N*K^2)) ≤ (N*(7*R*K))^2
  linarith only [sq_nonneg (N*R*K)]

end Orient.Vib.Pinned
