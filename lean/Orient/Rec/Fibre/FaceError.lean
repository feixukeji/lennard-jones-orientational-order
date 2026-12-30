import Orient.Rec.Fibre.MeanPatch
import Orient.Rec.Fibre.Operator

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre.Mesh
open Concrete

variable {P : Patch} {ℓ e : ℝ}

def sample (P : Patch) (ℓ : ℝ) (a : Fin 6) (b : Bool) : Patch :=
  fun i => scaled ℓ b (P (turn a b i))

lemma eu_turn (a i : Fin 6) (b : Bool) :
    turn a b (eu i) = eu (if b then a-i else a+i) := by
  fin_cases a <;> fin_cases i <;> cases b <;> decide

lemma iso_index (a : Fin 6) (b : Bool) : Function.Injective (turn a b) := by
  intro v w h
  have t : turn a b (v-w) = 0 := by
    have e := turn_add a b (v-w) w
    rw [sub_add_cancel,h] at e
    exact add_right_cancel (e.symm.trans (zero_add _).symm)
  exact sub_eq_zero.mp (hex_zero ((turn_hex a b (v-w)).symm.trans (by rw [t]; rfl)))

def spoke (P : Patch) (v : Lattice) (i : Fin 6) := P (v+eu i)-P v

lemma sample_spoke (v : Lattice) (a : Fin 6) (b : Bool) (i : Fin 6) :
    spoke (sample P ℓ a b) v i =
      scaled ℓ b (spoke P (turn a b v) (if b then a-i else a+i)) := by
  simp only [spoke,sample,turn_add,eu_turn,scaled_sub]

lemma sample_metric {v : Lattice} {a : Fin 6} {b : Bool} (hl : 0 < ℓ)
    (d : Defect P ℓ (turn a b v) e) (i : Fin 6) :
    |‖spoke (sample P ℓ a b) v i‖-1| ≤ 2*e ∧
    ‖spoke (sample P ℓ a b) v (i+1) - rot6 (spoke (sample P ℓ a b) v i)‖ ≤ 2*e := by
  rw [sample_spoke,sample_spoke,scaled_norm hl,scaled_step hl]
  constructor
  · rw [← div_eq_inv_mul,← div_self hl.ne',← sub_div,abs_div,abs_of_pos hl,div_le_iff₀ hl]
    exact (d.2 _).1
  rw [inv_mul_le_iff₀ hl,mul_comm ℓ]
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,← add_assoc]
    exact (d.2 _).2
  simp only [↓reduceIte]
  have u := (d.2 (a-(i+1))).2
  rw [show a-(i+1)+1 = a-i by abel] at u
  exact u

lemma strain_low {v : Lattice} {a : Fin 6} {b : Bool} (hl : 0 < ℓ)
    (d : Defect P ℓ (turn a b v) e) :
    strain (face (sample P ℓ a b) v) ≤ 144*e^2 :=
  face_strain (sample_metric hl d 0).1 (sample_metric hl d 0).2

lemma strain_high {v : Lattice} {a : Fin 6} {b : Bool} (hl : 0 < ℓ)
    (d : Defect P ℓ (turn a b v) e) :
    strain (reverseFace (sample P ℓ a b) v) ≤ 144*e^2 := by
  let Y := sample P ℓ a b
  have h : |‖spoke Y v 3‖-1| ≤ 2*e ∧ ‖spoke Y v 4-rot6 (spoke Y v 3)‖ ≤ 2*e :=
    sample_metric hl d 3
  have u : Y v-Y (v-(1,0)) = -spoke Y v 3 := by
    rw [spoke,show eu 3 = -(1,0) by decide,← sub_eq_add_neg,neg_sub]
  have w : Y v-Y (v-(0,1)) = -spoke Y v 4 := by
    rw [spoke,show eu 4 = -(0,1) by decide,← sub_eq_add_neg,neg_sub]
  change strain (reverseFace Y v) ≤ _
  rw [reverseFace,u,w]
  apply face_strain
  · rw [norm_neg]; exact h.1
  rw [map_neg,neg_sub_neg,norm_sub_rev]
  exact h.2

def parent (s : ℕ) (d : Lattice) := -(s:ℤ) • d
def corner (d : Lattice) := d ∈ ([(0,0),(1,0),(0,1),(1,1)] : List Lattice)

lemma parent_mem {s : ℕ} {d : Lattice} (hd : corner d) {i j : ℕ}
    (a : i ≤ 2*s) (b : j ≤ 2*s) : parent s d + lo i j ∈ ball (4*s) := by
  simp [corner] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> rw [in_ball] <;>
    simp [hex,rad,parent,lo] <;> omega

def window (P : Patch) (v : Lattice) : Patch := fun i => P (v+i)

lemma face_window (P : Patch) (v w : Lattice) : face (window P v) w = face P (v+w) := by
  simp only [face,window,add_assoc]

lemma reverse_window (P : Patch) (v w : Lattice) :
    reverseFace (window P v) w = reverseFace P (v+w) := by
  simp only [reverseFace,window,add_sub_assoc]

lemma parent_strain {s : ℕ} {d : Lattice} {E : ℝ} (a : Fin 6) (b : Bool)
    (hl : 0 < ℓ) (hd : corner d) (h : Measured ℓ s P E) :
    sumFaces (2*s) (window (sample P ℓ a b) (parent s d)) strain ≤ 288*E := by
  obtain ⟨e,t,c⟩ := h
  let F (v : Lattice) := turn a b (parent s d+v)
  have inj : Function.Injective F := fun _ _ eq => add_left_cancel (iso_index a b eq)
  let low := fun i : ℕ × ℕ => F (lo i.1 i.2)
  let high := fun i : ℕ × ℕ => F (hi i.1 i.2)
  have l (i) (m : i ∈ square (2*s)) : low i ∈ ball (4*s) :=
    (turn_mem _ _).mpr (parent_mem hd (index.mp m).1.le (index.mp m).2.le)
  have u (i) (m : i ∈ square (2*s)) : high i ∈ ball (4*s) := by
    have w : hi i.1 i.2 = lo (i.1+1) (i.2+1) := by simp [hi,lo]
    unfold high F
    rw [w]
    exact (turn_mem _ _).mpr (parent_mem hd (index.mp m).1 (index.mp m).2)
  have upper_bound (g : ℕ × ℕ → Lattice) (ig : Function.Injective g)
      (m : ∀ i ∈ square (2*s), g i ∈ ball (4*s)) : (∑ i ∈ square (2*s), e (g i)^2) ≤ E := by
    have w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr m)
      (f := fun i => e i^2) (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_image ig.injOn] at w
    exact w.trans c
  have il : Function.Injective low := fun i j m => by simpa [lo,Prod.ext_iff] using inj m
  have ih : Function.Injective high := fun i j m => by simpa [hi,Prod.ext_iff] using inj m
  calc
    _ ≤ ∑ i ∈ square (2*s), (144*e (low i)^2 + 144*e (high i)^2) := by
      apply Finset.sum_le_sum
      intro i m
      rw [face_window,reverse_window]
      exact add_le_add (strain_low hl (t _ (l i m))) (strain_high hl (t _ (u i m)))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      linarith [upper_bound _ il l,upper_bound _ ih u]

end Orient.Rec.Fibre.Mesh
