import Orient.Evo.Low.Cyclic

noncomputable section
open LJ LJ.Local Set
open scoped Classical Fin.CommRing
namespace Orient.Evo.Low
open Concrete

def spin (i : Fin 6) := turn i false

lemma spin_zero (i : Fin 6) : spin i 0 = 0 := by simp [spin,turn]
lemma spin_eu (i k : Fin 6) : spin i (eu k) = eu (i+k) := by revert i k; decide
lemma spin_add (i : Fin 6) (v w : Lattice) : spin i (v+w) = spin i v + spin i w := by
  simp only [spin,turn,Prod.fst_add,Prod.snd_add,add_smul]
  abel
lemma spin_smul (i : Fin 6) (n : ℤ) (v : Lattice) : spin i (n • v) = n • spin i v := by
  simp only [spin,turn,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul,smul_add]
lemma spin_turn (i k : Fin 6) (b : Bool) (v : Lattice) :
    spin i (turn k b v) = turn (i+k) b v := by
  unfold turn
  rw [spin_add,spin_smul,spin_smul,spin_eu,spin_eu]
  cases b <;> simp [add_assoc,sub_eq_add_neg]

lemma hex_le {v : Lattice} {n : ℕ} : v ∈ ball n ↔ hex v ≤ n := by
  rw [Concrete.ball,Finset.mem_filter,Concrete.box,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  unfold hex rad
  omega
lemma hex_zero (v : Lattice) : hex v = 0 ↔ v = 0 := by
  simp only [hex,rad,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  omega
lemma hex_add (v w : Lattice) : hex (v+w) ≤ hex v + hex w := by
  simp only [hex,rad,Prod.fst_add,Prod.snd_add,add_add_add_comm v.1 w.1 v.2 w.2]
  refine max_le (max_le ?_ ?_) ?_
  · exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
      ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _)))
  · exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
      ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)))
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))
lemma hex_eu (i : Fin 6) : hex (eu i) = 1 := Rigid.hex_one.mpr ⟨i,rfl⟩
lemma descend {v : Lattice} {n : ℕ} (h : hex v = n+1) :
    ∃ w i, v = w + eu i ∧ hex w ≤ n := by
  obtain ⟨i,hi⟩ := hd_step (m := n) (p := v) (by unfold hd; unfold hex rad at h; omega)
  exact ⟨v-eu i,i,(sub_add_cancel _ _).symm,by unfold hex rad; unfold hd at hi; omega⟩

variable {X Y : Patch} {l θ τ : ℝ} {x : Plane} {s : ℕ}
namespace RegularNet
variable (h : RegularNet X l θ τ)
include h

lemma local_spin (m : Y ∈ placements (range X) x s)
    (a : 0 < factor (range X) l τ s Y)
    {v w : Lattice} (hv : hex v ≤ 4*s) (eq : Y v = X w) :
    ∃ i : Fin 6, ∀ k : Fin 6, Y (v+eu k) = X (w+eu (i+k)) := by
  have t (i : Fin 6) : v+eu i ∈ ball (4*s+1) := hex_le.mpr
    ((hex_add v _).trans (by rw [hex_eu]; omega))
  have mem : v ∈ ball (4*s+1) := hex_le.mpr (by omega)
  have inj : Function.Injective (fun k => Y (v+eu k)) :=
    fun i k e => eu_inj (add_left_cancel (m.2.1 (t i) (t k) e))
  have nodes (k : Fin 6) : Y (v+eu k) ∈ range X ∧ Y (v+eu k) ≠ X w := by
    refine ⟨m.2.2.1 (t k),?_⟩
    intro d
    exact eu_ne k (add_left_cancel ((m.2.1 (t k) mem (d.trans eq.symm)).trans (add_zero _).symm))
  have nz : Concrete.star (range X) l τ (2*τ) 1.3 (X w) (fun i => Y (v+eu i)) ≠ 0 := by
    rw [← eq]
    exact fun z => a.ne' (Finset.prod_eq_zero (hex_le.mpr hv) z)
  obtain ⟨i,e⟩ := h.cyclic w inj nodes (by linarith [h.small]) (by linarith [h.upper]) nz
  exact ⟨i,fun k => congrFun e k⟩

lemma develops {u : Lattice} (m : Y ∈ placements (range X) (X u) s)
    (a : 0 < factor (range X) l τ s Y) :
    ∃ i, ∀ v, hex v ≤ 4*s+1 → Y v = X (u+spin i v) := by
  obtain ⟨i,d⟩ := h.local_spin m a (v := 0) (by simp [hex,rad]) m.1
  have step (n : ℕ) (v : Lattice) (hv : hex v ≤ n) (hn : n ≤ 4*s) :
      Y v = X (u+spin i v) ∧ ∀ k, Y (v+eu k) = X (u+spin i v + eu (i+k)) := by
    induction n generalizing v with
    | zero =>
      have e := (hex_zero v).mp (Nat.eq_zero_of_le_zero hv)
      subst v
      rw [spin_zero,add_zero]
      exact ⟨m.1,d⟩
    | succ n ih =>
      rcases (Nat.le_succ_iff.mp hv) with k|e
      · exact ih v k (by omega)
      obtain ⟨w,k,rfl,hw⟩ := descend e
      obtain ⟨wEq,y⟩ := ih w hw (by omega)
      have vEq : Y (w+eu k) = X (u+spin i (w+eu k)) := by
        rw [y,spin_add,spin_eu,add_assoc]
      obtain ⟨j,b⟩ := h.local_spin m a (hv.trans hn) vEq
      have back := b (k+3)
      rw [eu_rev,add_neg_cancel_right,wEq,spin_add,spin_eu,← add_assoc] at back
      have same : j = i := by
        have z := h.injective back
        rw [← add_assoc j k 3,eu_rev,← sub_eq_add_neg,eq_sub_iff_add_eq] at z
        exact add_right_cancel (eu_inj (add_left_cancel z))
      subst j
      exact ⟨vEq,b⟩
  refine ⟨i,fun v hv => ?_⟩
  rcases Nat.le_succ_iff.mp hv with k|e
  · exact (step _ v k le_rfl).1
  obtain ⟨w,k,rfl,hw⟩ := descend e
  rw [(step _ w hw le_rfl).2 k,spin_add,spin_eu,add_assoc]

end RegularNet
end Orient.Evo.Low
