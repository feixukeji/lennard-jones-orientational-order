import Orient.Vib.Gra.Relabel
import Orient.Vib.Gra.Count

/-! Value and shallow-root bounds at each dyadic length on a separated
physical list, without any assumption of a common lattice chart. -/
noncomputable section
open LJ hiding phi
open Finset Orient.Concrete
open scoped Classical
namespace Orient.Vib.Root

variable {ι : Type} [Fintype ι] {η L δ t : ℝ} {U : Correction} {x : ι → Plane}
  {i : ι} {I : Finset ι}

def shellValue (U : Correction) (x : ι → Plane) (I : Finset ι) (i : ι) (k : ℕ) :=
  planeRank U x I i (2^k) - if k = 0 then 0 else planeRank U x I i (2^k/2)

omit [Fintype ι] in
lemma shell_sum (U : Correction) (x : ι → Plane) (I : Finset ι) (i : ι) (k : ℕ) :
    (∑ m ∈ range (k+1), shellValue U x I i m) = planeRank U x I i (2^k) := by
  induction k with
  | zero => simp [shellValue]
  | succ k ih =>
    rw [sum_range_succ,ih,shellValue,ite_eq_right (Nat.succ_ne_zero _),pow_succ,
      mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    ring

lemma physical_list (h : Regular η L U) (hη : 0 < η) (hi : i ∈ I)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → η < ‖x i - x j‖) (k : ℕ) :
    ∃ (V : Finset Lattice) (z : Patch), 0 ∉ V ∧ z 0 = 0 ∧ Apart η z (insert 0 V) ∧
      (V.card:ℝ) ≤ (4/η+5)^2*((2:ℝ)^k)^2 ∧ shellValue U x I i k = phi U V k z := by
  let t := (2:ℝ)^k
  have t1 : 1 ≤ t := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have tp : 0 < t := zero_lt_one.trans_le t1
  let J := (I.erase i).filter fun j => ‖x j-x i‖ < t
  have sub : J ⊆ I.erase i := filter_subset _ _
  let f := Fintype.equivFin ι
  let v : ι → Lattice := fun j => ((f j).val-(↑(f i).val:ℤ),0)
  have inj : Function.Injective v := by
    intro j m eq
    apply f.injective
    apply Fin.ext
    have u := congrArg Prod.fst eq
    simp only [v] at u
    omega
  have vi : v i = 0 := by simp [v]
  let V := J.image v
  let z := fun a : Lattice => if h : ∃ j, v j = a then x h.choose-x i else 0
  have eval (j) : z (v j) = x j-x i := by
    have e : ∃ m, v m = v j := ⟨j,rfl⟩
    unfold z
    rw [dite_eq_left e,inj e.choose_spec]
  have bound (a) (ha : a ∈ insert 0 V) : ∃ j ∈ I, v j = a := by
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨_,hi,vi⟩
    obtain ⟨j,hj,e⟩ := mem_image.mp ha
    exact ⟨j,mem_of_mem_erase (sub hj),e⟩
  refine ⟨V,z,?_,by rw [← vi,eval,sub_self],?_,?_,?_⟩
  · intro h
    obtain ⟨j,hj,eq⟩ := mem_image.mp h
    exact (mem_erase.mp (sub hj)).1 (inj (eq.trans vi.symm))
  · intro a ha b hb ne
    obtain ⟨j,hj,rfl⟩ := bound _ ha
    obtain ⟨m,hm,rfl⟩ := bound _ hb
    rw [eval,eval,sub_sub_sub_cancel_right]
    exact sep _ hj _ hm (fun h => ne (congrArg v h))
  · have ss : LJ.Local.Sep η x J := fun j hj m hm ne => (sep _
      (mem_of_mem_erase (sub hj)) _ (mem_of_mem_erase (sub hm)) ne).le
    have n := count_disc hη tp.le ss (x i) (fun _ hj => (mem_filter.mp hj).2.le)
    rw [show V.card = J.card from card_image_of_injective _ inj,← mul_pow]
    apply n.trans
    apply pow_le_pow_left₀ (by positivity)
    change 4*t/η + 5 ≤ (4/η + 5)*t
    simp only [div_eq_mul_inv]
    linarith
  · have m (u : ℝ) (hu : 0 < u) (le : u ≤ t) :
        planeRank U x I i u = insertion U V u z :=
      on_chart h hu sep hi sub (fun _ hj hd => mem_filter.mpr ⟨hj,hd.trans_le le⟩)
        inj.injOn (LinearIsometryEquiv.refl _ _) (Subset.refl _) (fun j _ => eval j)
        (fun _ ha hn => (hn ha).elim)
    rw [shellValue,phi,m _ tp le_rfl,m _ (half_pos tp) (half_le_self tp.le)]

theorem shell_bound (h : Regular η L U) (hn : PlaneNorm η U δ) (hd : 0 ≤ δ)
    (hη : 0 < η) (hi : i ∈ I) (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → η < ‖x i - x j‖)
    (k : ℕ) :
    |shellValue U x I i k| ≤ (1+(4/η+5)^2*4^6)*δ*(1/16:ℝ)^k := by
  obtain ⟨V,z,hv,hz,a,n,e⟩ := physical_list h hη hi sep k
  rw [e]
  by_cases hk : k = 0
  · subst k
    simp only [phi,ite_true,sub_zero,pow_zero,mul_one]
    exact (insertion_bound hn hz hv a _).trans (le_mul_of_one_le_left hd
      (le_add_of_nonneg_right (by positivity)))
  refine (phi_bound hn hd hz hv a hk).trans
    ((mul_le_mul_of_nonneg_right n (by positivity)).trans ?_)
  rw [show (1/16:ℝ)^k = ((2:ℝ)^k)⁻¹^4 by
    rw [inv_pow,← pow_mul,mul_comm k,pow_mul,← inv_pow]; norm_num]
  field_simp
  linarith only [mul_nonneg hd (sq_nonneg η)]

end Orient.Vib.Root
