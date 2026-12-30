import Orient.Vib.Mod.Periodic
import Orient.Vib.Fin.Homogeneous
import Mathlib.Algebra.Order.Chebyshev

/-! A translated, rotated rectangle of side at most a quarter period
uses each directed edge at most once. -/
noncomputable section
open LJ LJ.Local Finset Orient.Concrete Orient.Vib.FinVol
namespace Orient.Vib.Mod

variable {M s : ℕ}

private lemma recover {a x y : ℤ} (h : 0 < M)
    (e : ((a+x) % M).toNat = ((a+y) % M).toNat)
    (h₁ : x-y < M) (h₂ : y-x < M) : x = y := by
  have q := congrArg (fun n : ℕ => (n:ℤ)) e
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))] at q
  have z {b c : ℤ} (he : b % M = c % M) (hp : 0 ≤ b-c) (hl : b-c < M) : b = c := by
    have f : (b-c) % M = 0 := by
      rw [sub_eq_add_neg,← Int.emod_add_emod,he,Int.emod_add_emod,add_neg_cancel,Int.zero_emod]
    rw [Int.emod_eq_of_lt hp hl] at f
    omega
  rcases le_total x y with p|p
  · have := z q.symm (by omega) (by omega); omega
  have := z q (by omega) (by omega); omega

lemma local_inj (h : 0 < M) (i : Sites M) {v w : Lattice}
    (p : v.1-w.1 < M) (q : w.1-v.1 < M) (r : v.2-w.2 < M) (t : w.2-v.2 < M)
    (e : translation h v i = translation h w i) : v = w :=
  Prod.ext (recover (a := i.1.val) h (congrArg (fun j => j.1.val) e) p q)
    (recover (a := i.2.val) h (congrArg (fun j => j.2.val) e) r t)

lemma turn_add (k : Fin 6) (b : Bool) (v w : Lattice) :
    turn k b (v+w) = turn k b v + turn k b w := by
  simp only [turn,Prod.fst_add,Prod.snd_add,add_smul]; abel

private lemma turn_small (k : Fin 6) (b : Bool) {p q : ℕ × ℕ}
    (hp : p ∈ range s ×ˢ range s) (hq : q ∈ range s ×ˢ range s) (hm : 4*s ≤ M) :
    let v := turn k b (p.1,p.2)
    let w := turn k b (q.1,q.2)
    v.1-w.1 < M ∧ w.1-v.1 < M ∧ v.2-w.2 < M ∧ w.2-v.2 < M ∧ (v = w → p = q) := by
  simp only [mem_product,mem_range] at hp hq
  have u : ∀ k : Fin 6, ∀ b : Bool,
      let v := turn k b (p.1,p.2)
      let w := turn k b (q.1,q.2)
      v.1-w.1 < M ∧ w.1-v.1 < M ∧ v.2-w.2 < M ∧ w.2-v.2 < M ∧ (v = w → p = q) := by
    intro j a
    fin_cases j <;> cases a <;>
      norm_num [turn,eu,Prod.ext_iff,Prod.smul_fst,Prod.smul_snd] <;> omega
  exact u k b

lemma rotated_inj (h : 0 < M) (hm : 4*s ≤ M) (i : Sites M) (k : Fin 6) (b : Bool)
    (v : Lattice) :
    Set.InjOn (fun p : ℕ × ℕ => translation h (turn k b (v+((p.1:ℤ),(p.2:ℤ)))) i)
      ↑(range s ×ˢ range s) := by
  intro p hp q hq e
  obtain ⟨a,c,d,f,g⟩ := turn_small k b hp hq hm
  apply g
  apply local_inj h (translation h (turn k b v) i) a c d f
  simp only [turn_add,translation,Crystal.shift] at e
  exact e

lemma nearest_spoke {ι : Type} (A : Crystal ι) (j : Fin 6) : A.grad (eu j) ≤ A.nearest := by
  have h : eu j = e ∨ eu j = R e ∨ eu j = R (R e) ∨
      eu j = -e ∨ eu j = -R e ∨ eu j = -R (R e) := by revert j; decide
  unfold Crystal.nearest orbit
  rcases h with h|h|h|h|h|h <;> simp only [h,A.grad_neg] <;>
    linarith [A.grad_nn e,A.grad_nn (R e),A.grad_nn (R (R e))]

lemma spoke_sum (h : 0 < M) (u : Field M) (j : Fin 6) {ι : Type} (S : Finset ι)
    (r : ι → Sites M) (hr : Set.InjOn r ↑S) :
    ∑ p ∈ S, ‖periodic u (r p) (eu j)-u (r p)‖^2 ≤ edges u := by
  have a := nearest_spoke (torus h u) j
  rw [Crystal.grad,tsum_fintype] at a
  simp only [diff_eq] at a
  rw [edges_eq h]
  refine le_trans ?_ a
  classical
  rw [← sum_image hr (f := fun i => ‖periodic u i (eu j)-u i‖^2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

lemma sum_square {E ι : Type} [NormedAddCommGroup E] (S : Finset ι) (f : ι → E) :
    ‖∑ i ∈ S, f i‖^2 ≤ S.card * ∑ i ∈ S, ‖f i‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq

end Orient.Vib.Mod
