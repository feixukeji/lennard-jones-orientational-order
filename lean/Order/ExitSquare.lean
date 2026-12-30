import Order.LayerFields
import Order.LiftedMass

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol Cpl

theorem exit_square {M n a : ℕ} (p : Frame (enlarged n a) M)
    (fit : 4*(n+2*a) ≤ M) (hn : 1 ≤ n) (P : Patch) (ζ : Lattice → ℝ) :
    let D := enlarged n a
    let Z := p.lift ζ • p.extend P
    normSq (cutoff D ζ * components D P) ≤ 8*((n:ℝ)+2*a)^2 * Mod.edges Z := by
  intro D Z
  have mass : squares Z = normSq (cutoff D ζ * components D P) :=
    (lifted_mass (S := ∅) (ζ := ζ) p (empty_subset _) (by simp) P).2.1
  let L := n+2*a
  let d := Vib.side L 0
  have exit (i : Sites M) (hi : p.lift ζ i ≠ 0) : periodic Z i d = 0 := by
    obtain ⟨v,hv,rfl,_⟩ := p.support i hi
    rw [reindex p.pos,p.shift]
    have outside : ∀ w ∈ D, p.atSite w ≠ p.atSite (v+d) := by
      intro w hw eq
      simp only [D,enlarged,mem_product,mem_Ico] at hv hw
      have same : w = v+d := by
        refine Mod.local_inj p.pos p.base ?_ ?_ ?_ ?_ eq <;>
          simp only [d,L,Vib.side,Prod.fst_add,Prod.snd_add] <;> omega
      have fst := congrArg Prod.fst same
      simp only [d,L,Vib.side,Prod.fst_add] at fst
      omega
    unfold Z
    rw [Pi.smul_apply',p.extend_off P outside,smul_zero]
  let A := torus p.pos Z
  have lower : squares Z ≤ A.grad d := by
    unfold A squares Crystal.grad
    rw [tsum_fintype]
    refine sum_le_sum fun i _ => ?_
    rw [Vib.diff_eq]
    by_cases hi : p.lift ζ i = 0
    · have zero : Z i = 0 := by simp only [Z,Pi.smul_apply',hi,zero_smul]
      rw [zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    rw [exit i hi,zero_sub,norm_neg]
  have head : A.grad d ≤ orbit A.grad d :=
    (le_add_of_nonneg_right (A.grad_nn _)).trans (le_add_of_nonneg_right (A.grad_nn _))
  have path : orbit A.grad d ≤ (L:ℝ)^2 * Mod.edges Z := by
    rw [Mod.edges_eq p.pos]
    exact A.path_bound L 0 (by unfold L; omega)
  rw [← mass]
  refine (lower.trans (head.trans path)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Mod.edges_nn _)
  unfold L
  push_cast
  exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)

end Orient.Vib.Block
