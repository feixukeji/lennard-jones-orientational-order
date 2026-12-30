import Order.ReadForms
import Order.ReadCenter
import Order.RelativeEnergy

noncomputable section
open LJ Real Finset
open scoped RealInnerProductSpace Classical
namespace Orient.Vib.Block
open Concrete Cpl FinVol

variable {N d M a : ℕ} {t c B : ℝ}

lemma gradient_at {S : Finset Lattice} (f : Lattice → Fin N) (L : Read N)
    (i : Fin (Swap.Str.edges S).card × Fin 2) :
    (L ((region S f).diff i))^2 ≤ Swap.Str.gradient S (field f L) := by
  let e := point (Swap.Str.edges S) i.1
  let P := field f L
  let X := P (e.1+LJ.Local.eu e.2) - P e.1
  have eq : L ((region S f).diff i) = X i.2 := by
    exact (congrArg L (chart_edge_eval S f i.1 i.2)).trans (L.map_sub _ _)
  rw [eq,← sq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le X i.2) 2).trans ?_
  exact single_le_sum (f := fun w : Lattice × Fin 6 => ‖P (w.1+LJ.Local.eu w.2)-P w.1‖^2)
    (fun _ _ => sq_nonneg _) (point_mem _ i.1)

lemma terminal_read (hm : 16 ≤ M) (ht : 0 < t) (hc : 0 < c)
    (half : 2*a ≤ patchSize M) (hb : 1 ≤ B) (budget : 48 ≤ B*c)
    (f : Lattice → Fin N) (U : Law d (N*2))
    (form : ∀ z w, let X := field f (evaluate U.A w)
      let D := enlarged (patchSize M) a
      c/12*Swap.Str.gradient D X + 2*t*Swap.Str.mass₂ D X ≤ Mod.D₂ U.K z w w) :
    let S := region (enlarged (patchSize M) a) f
    (∀ i, U.dual B (S.diff i)) ∧
      ∀ i, U.dual (B/weight M (√(2*t))) (S.dir M (√(2*t)) i) := by
  intro S
  let D := enlarged (patchSize M) a
  have mp : 0 < (M:ℝ) := Nat.cast_pos.mpr (by omega)
  have bp := zero_lt_one.trans_le hb
  have grad (z w) :
      4*Swap.Str.gradient D (field f (evaluate U.A w)) ≤ B*Mod.D₂ U.K z w w := by
    have h := (le_add_of_nonneg_right
      (mul_nonneg (by positivity : 0 ≤ 2*t) (show 0 ≤ Swap.Str.mass₂ D (field f (evaluate U.A w))
        from sum_nonneg fun _ _ => sq_nonneg _))).trans (form z w)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h bp.le)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [budget]) (sum_nonneg fun _ _ => sq_nonneg _)
  constructor
  · intro i z w
    rw [← evaluate_apply]
    refine (gradient_at f (evaluate U.A w) i).trans (le_trans ?_ (grad z w))
    exact le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  rintro ⟨i,j⟩ z w
  let L := evaluate U.A w
  let P := field f L
  have nn : 0 ≤ Swap.Str.gradient D P := sum_nonneg fun _ _ => sq_nonneg _
  have total := (le_add_of_nonneg_left (mul_nonneg (by positivity : 0 ≤ c/12) nn)).trans (form z w)
  rw [← evaluate_apply,div_mul_eq_mul_div,le_div_iff₀ (weight_pos mp _),Box.dir]
  split
  next large =>
    rw [(Mod.large_mass (by omega : 0 < M) ((mass_iff (by omega) ht).mpr large)).2]
    have h : ‖P (point D i)‖^2 ≤ Swap.Str.mass₂ D P :=
      single_le_sum (f := fun v => ‖P v‖^2) (fun _ _ => sq_nonneg _) (point_mem _ _)
    change (P (point D i) j)^2 * _ ≤ _
    rw [mul_comm,← sq_abs]
    have mass := (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (P (point D i)) j) 2).trans h
    refine le_trans (mul_le_mul_of_nonneg_left mass (by positivity)) ?_
    exact total.trans (le_mul_of_one_le_left ((mul_nonneg (by positivity)
      (show 0 ≤ Swap.Str.mass₂ D P from sum_nonneg fun _ _ => sq_nonneg _)).trans total) hb)
  next small =>
    rw [show L (S.ctrDir (i,j)) = (P (point D i)-Concrete.mean D P) j from
      ctr_eval D f i j L,Cpl.weight,max_eq_left (not_le.mp small).le,one_pow,mul_one_div,
      div_le_iff₀ (by positivity)]
    let Q (v : Lattice) := P v-Concrete.mean D P
    have a₀ : ‖Q (point D i)‖^2 ≤ Swap.Str.mass₂ D Q :=
      single_le_sum (f := fun v => ‖Q v‖^2) (fun _ _ => sq_nonneg _) (point_mem _ _)
    change (Q (point D i) j)^2 ≤ _
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (Q (point D i)) j) 2).trans
      (a₀.trans ((collar_scatter (h := a) (size_pos M) P).trans ?_))
    have side : (patchSize M:ℝ)+2*a ≤ M := by
      exact_mod_cast (show patchSize M+2*a ≤ M by have := (scale_bounds hm).1; omega)
    rw [mul_right_comm]
    exact mul_le_mul (grad z w) (pow_le_pow_left₀ (by positivity) side _) (sq_nonneg _)
      ((mul_nonneg (by norm_num) nn).trans (grad z w))

end Orient.Vib.Block
