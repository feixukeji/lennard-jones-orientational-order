import Orient.Observable
import LJExp.Tempered
import SunHu.Tempered

open MeasureTheory LJ LJ.Local
namespace Orient

theorem gibbs_iff {m n β μ : ℝ} {P : Measure Config}
    (hn : 6 ≤ n) (hm : n < m) (hb : 0 < β) :
    LJ.Exp.IsGibbs m n β μ P ↔ LJ.LowStatement.GibbsState m n β μ P := by
  have hn' : 2 < n := by linarith
  -- On a tempered exterior the interaction sums converge for every insertion.
  have hw (S : Config) (hS : Tempered S) (z : Plane) (s : ℝ) {k : ℕ} (x : Fin k → Plane) :
      Exp.gWeight m n β μ (S.out (Local.square z s)) x =
        LowStatement.boltz m n β μ (S.out (Local.square z s)) x := by
    have hTf := ne_top_of_le_ne_top (Exp.Tf_ne_top_of_tempered (n := n) (by linarith) hS)
      (Exp.Tf_out_square_le n S z s 0)
    unfold Exp.gWeight LowStatement.boltz LowStatement.outerV
    exact ite_eq_left fun i => (Exp.summable_iff hn' hm _ (x i)).mpr
      (Exp.nb_ne_top_of_Tf (by linarith) hTf (x i))
  constructor
  · intro hP
    have hN : SunHu.N = N 0 := by
      rw [N, tr_zero]
      exact funext SunHu.N_eq
    have hT := SunHu.Maximal.tempered (Exp.gibbsStationary m n β μ hn' hm hb P hP) (by
      rw [hN]
      exact (N_lp hn' hm hb hP).integrable_sq)
    refine ⟨hP.prob, hT, fun z s hs f hf => ?_⟩
    rw [hP.dlr z s hs f hf]
    refine lintegral_congr_ae ?_
    filter_upwards [hT] with S hS
    simp only [Exp.partG, LowStatement.partOut, hw S hS z s]
  · intro hP
    let := hP.prob
    refine ⟨hP.prob, fun z s hs => ?_, fun z s hs f hf => ?_⟩
    · -- Testing DLR with one forces Z⁻¹ * Z = 1 almost surely.
      let Z (S : Config) :=
        LowStatement.partOut m n β μ (Local.square z s) (S.out (Local.square z s))
      have h1 := hP.dlr z s hs (fun _ => 1) measurable_const
      simp only [mul_one, lintegral_const, measure_univ] at h1
      have he : (fun S => (Z S)⁻¹ * Z S) =ᵐ[P] fun _ => 1 := by
        refine ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun S => ENNReal.inv_mul_le_one (Z S))
          (ne_of_eq_of_ne h1.symm ENNReal.one_ne_top) aemeasurable_const ?_
        simp only [lintegral_const, measure_univ, mul_one]
        exact h1.le
      filter_upwards [he, hP.tempered] with S hS hT htop
      simp only [Exp.partG, hw S hT z s] at htop
      change Z S = ⊤ at htop
      simp [htop] at hS
    · rw [hP.dlr z s hs f hf]
      refine lintegral_congr_ae ?_
      filter_upwards [hP.tempered] with S hS
      simp only [Exp.partG, LowStatement.partOut, hw S hS z s]

end Orient
