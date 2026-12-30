import Orient.Vib.Gra.Localize
import LJLocal.Packing

/-! Quadratic counts at a fixed separation, and the resulting inverse
square bound for the whole periodic insertion error. -/
noncomputable section
open LJ LJ.Local Orient.Concrete Finset
namespace Orient.Vib.Root
variable {η r δ t : ℝ}

theorem count_disc {ι : Type} (hη : 0 < η) (hr : 0 ≤ r) {I : Finset ι}
    {x : ι → Plane} (sep : Sep η x I) (z : Plane) (inside : ∀ i ∈ I, ‖x i-z‖ ≤ r) :
    (I.card:ℝ) ≤ (4*r/η+5)^2 := by
  let f := fun i => cellIdx (η/2) (x i-z)
  let N := ⌈2*r/η+1⌉₊
  have hi : Set.InjOn f I := by
    intro i a j b e
    by_contra ne
    have h := norm_sq_lt_of_cellIdx_eq (half_pos hη) e
    rw [sub_sub_sub_cancel_right] at h
    nlinarith [pow_le_pow_left₀ hη.le (sep i a j b ne) 2]
  have mem : I.image f ⊆ Concrete.box N := by
    intro y hy
    obtain ⟨i,a,rfl⟩ := mem_image.mp hy
    have m (k : Fin 2) : ⌊(x i-z) k/(η/2)⌋ ∈ Icc (-(N:ℤ)) N := by
      have u : |(x i-z) k| ≤ ‖x i-z‖ := by
        apply le_of_sq_le_sq _ (norm_nonneg _)
        rw [sq_abs,norm_sq_coord]
        fin_cases k <;> simp <;> positivity
      have w : |(x i-z) k/(η/2)| ≤ 2*r/η := by
        rw [abs_div,abs_of_pos (half_pos hη)]
        exact (div_le_div_of_nonneg_right (u.trans (inside i a)) (half_pos hη).le).trans_eq
          (by ring)
      have b : 2*r/η+1 ≤ N := Nat.le_ceil _
      have s := Int.floor_le ((x i-z) k/(η/2))
      have d := Int.lt_floor_add_one ((x i-z) k/(η/2))
      rw [mem_Icc]
      constructor
      · exact_mod_cast (show -(N:ℝ) ≤ ↑⌊(x i-z) k/(η/2)⌋ by linarith [(abs_le.mp w).1])
      exact_mod_cast (show (↑⌊(x i-z) k/(η/2)⌋:ℝ) ≤ N by linarith [(abs_le.mp w).2])
    exact mem_product.mpr ⟨m 0,m 1⟩
  have a := card_le_card mem
  rw [card_image_of_injOn hi,Concrete.box,card_product,Int.card_Icc,
    show ((N:ℤ)+1- -N).toNat = 2*N+1 by omega,← pow_two] at a
  have b : (N:ℝ) < 2*r/η+1+1 := Nat.ceil_lt_add_one (by positivity)
  refine (Nat.cast_le.mpr a).trans ?_
  push_cast
  apply pow_le_pow_left₀ (by positivity) _ 2
  simp only [div_eq_mul_inv] at b ⊢
  linarith

lemma domain_radius {p : Period} {x : Plane} (hx : x ∈ p.domain) : ‖x‖ ≤ 2*p.L := by
  have pos := p.pos
  have len (i : Lattice) (hi : ‖pt i‖ = 1) : ‖p.shift i‖ = p.L := by
    rw [Period.shift,LinearIsometryEquiv.norm_map,pt_scale,norm_smul,
      Real.norm_of_nonneg pos.le,hi,mul_one]
  obtain ⟨s,hs,t,ht,rfl⟩ := hx
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,len (1,0) norm_e,len (0,1) (by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
    norm_num [norm_sq]),Real.norm_of_nonneg hs.1,Real.norm_of_nonneg ht.1]
  linarith [mul_le_mul_of_nonneg_right hs.2.le pos.le,mul_le_mul_of_nonneg_right ht.2.le pos.le]

lemma placed_count {b : Record} {p : Period} {y : b.Space} (hη : 0 < η)
    (sep : separated p η (b.placed p y)) (card : (b.placed p y).card = b.fixed+b.free) :
    (b.fixed:ℝ)+b.free ≤ (8*p.L/η+5)^2 := by
  let x := fun i => p.wrap (b.pos y i)
  have m (i) : vertex b p y i ∈ b.placed p y := by
    rw [vertices_eq]; exact mem_image_of_mem _ (mem_univ _)
  have e : Sep η x univ := by
    intro i _ j _ ne
    have h := sep _ (m i) _ (m j) ((labels_injective card).ne ne)
    have a := sep_le p (x i) (x j) 0
    rw [Period.shift,triPoint_zero,map_zero,add_zero] at a
    exact h.le.trans a
  have a := count_disc hη (r := 2*p.L) (by have := p.pos; positivity) e 0 (fun i _ => by
    rw [sub_zero]; exact domain_radius (wrap_spec p _).1)
  rw [card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_add,show (4:ℝ)*(2*p.L) = 8*p.L by ring] at a
  exact a

theorem total_cost {C : ℝ} {N : ℕ} (hd : 0 ≤ δ) (ht : 0 < t) (hc : 0 ≤ C)
    (card : (N:ℝ) ≤ C*t^2) :
    N*cost δ t N ≤ δ*C*(64*C+1)/t^2 := by
  have a : δ/(1+t)^4 ≤ δ/t^4 := by gcongr; linarith
  unfold cost
  refine (mul_le_mul card (add_le_add (mul_le_mul_of_nonneg_right card (by positivity)) a)
    (by positivity) (by positivity)).trans_eq ?_
  field_simp
  ring

end Orient.Vib.Root
