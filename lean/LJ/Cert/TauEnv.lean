import LJ.Num.TauMain
import LJ.Cert.TauRes
import LJ.Cert.TauCells0
import LJ.Cert.TauCells1
import LJ.Cert.TauCells2
import LJ.Cert.TauCells3
import LJ.Cert.TauCells4
import LJ.Cert.TauCells5
import LJ.Cert.TauCells6
import LJ.Cert.TauCells7
import LJ.Cert.TauCells8
import LJ.Cert.Quad
import LJ.Cert.Block

/-! The certificates of the one-parameter family of profiles, put together. -/

namespace LJCert

open LJCheck
open OAI.SharpPlanar (X CardinalData)

theorem tauChecks : TauChecks quadS refTS :=
  ⟨tauTail_ok, tauOrigin_ok, tauCells0, tauCells1, tauCells2, tauCells3, tauCells4, tauCells5,
    tauCells6, tauCells7, tauCells8⟩

theorem pcore_of_checkP {qs : String} (h : checkP qs = true) :
    checkPCore (mkCtx (parseQuad qs)) = true := by
  unfold checkP at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  exact h.2

theorem tauEnv : ∃ (Ap Am : Fv →ₗ[ℝ] Fv) (x : ℕ → X × X), TauEnv quadS refTS Ap Am x := by
  obtain ⟨Ap, Am, hA⟩ := blockOk_of_check quadS invS quad_ok block_ok
  obtain ⟨ok, x, hf, hc⟩ := tauRes_sound quad_ok tauRes_ok hA
  exact ⟨Ap, Am, x, ok, pcore_of_checkP p_ok, tauChecks, hA, hf, hc⟩

theorem sol_dir {t : ℝ} (ht : 3714 / 1024 ≤ t) :
    ∃ p q : CardinalData, Sol (tgJ t (dirA t) (dirB t) 0) (dirFree t) 0 1 p q := by
  obtain ⟨_, _, _, env⟩ := tauEnv
  exact LJCheck.sol_dir env ht

theorem sol_dual {t : ℝ} (ht : 3714 / 1024 ≤ t) :
    ∃ o ≤ 2, ∃ p q : CardinalData, Sol (tgJ t (dualA t) (dualN t) 0) (dualFree t) o 0 p q := by
  obtain ⟨_, _, _, env⟩ := tauEnv
  exact LJCheck.sol_dual env ht

end LJCert
