import Order.RadialJetsBounds
import LJLocal.Packing
import Orient.Swap.Loc.Survival

noncomputable section
open LJ Filter Real
open scoped Classical
namespace Orient.Swap.Jet.Radial
open Concrete

variable {X : Cloud} {A B : ℝ}

private def VectorFits (X : Cloud) (A : ℝ) (F : Map → Plane) :=
  ∀ i : Fin 2, Fits X A (fun u => F u i)

private def PairFits (X : Cloud) (A : ℝ) (F : Map → Plane × Plane) :=
  VectorFits X A (fun u => (F u).1) ∧ VectorFits X A (fun u => (F u).2)

private lemma VectorFits.sub {F G : Map → Plane} (h : VectorFits X A F) (k : VectorFits X B G) :
    VectorFits X (A+B) (fun u => F u - G u) :=
  fun i => (h i).sub (k i)

private lemma VectorFits.add {F G : Map → Plane} (h : VectorFits X A F) (k : VectorFits X B G) :
    VectorFits X (A+B) (fun u => F u + G u) :=
  fun i => (h i).add (k i)

private lemma PairFits.sub {F G : Map → Plane × Plane} (h : PairFits X A F)
    (k : PairFits X B G) : PairFits X (A+B) (fun u => F u - G u) :=
  ⟨h.1.sub k.1,h.2.sub k.2⟩

private lemma PairFits.mono {F : Map → Plane × Plane} (h : PairFits X A F)
    (ab : A ≤ B) : PairFits X B F :=
  ⟨fun i => (h.1 i).mono ab,fun i => (h.2 i).mono ab⟩

private lemma PairFits.smul {F : Map → Plane × Plane} (h : PairFits X A F) (c : ℝ) :
    PairFits X (|c| * A) (fun u => c • F u) :=
  ⟨fun i => (h.1 i).scale c,fun i => (h.2 i).scale c⟩

private lemma pair_sum {ι : Type} (s : Finset ι) (F : ι → Map → Plane × Plane)
    (h : ∀ i, PairFits X A (F i)) :
    PairFits X (s.card*A) (fun u => ∑ i ∈ s, F i u) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul,Finset.sum_empty]
    have z : Fits X 0 (fun _ => 0) := ⟨continuousAt_const,zero_bound X 8⟩
    exact ⟨fun _ => z,fun _ => z⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    rw [add_comm ((s.card:ℝ)*A)]
    exact ⟨(h i).1.add ih.1,(h i).2.add ih.2⟩

private lemma columns_fit {F G : Map → Plane} (h : VectorFits X A F) (k : VectorFits X B G) :
    PairFits X (A+2*B) (fun u => columns (F u) (G u)) := by
  have a := (h 0).2.nonneg
  have b := (k 0).2.nonneg
  refine ⟨fun i => (h i).mono (by linarith),fun i => ?_⟩
  refine ((((k i).scale 2).sub (h i)).scale (√3)⁻¹).mono ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (√3)⁻¹),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have one : 1 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ one)).trans_eq (add_comm ..)

variable {Y : Map → Patch}

private lemma cell_fit (h : ∀ i, VectorFits X A (fun u => Y u i)) (v : Lattice) :
    PairFits X (6*A) (fun u => cell (Y u) v) := by
  have x := ((h (v+(1,0))).sub (h v)).add ((h (v+(1,1))).sub (h (v+(0,1))))
  have y := ((h (v+(0,1))).sub (h v)).add ((h (v+(1,1))).sub (h (v+(1,0))))
  refine ((columns_fit x y).smul 2⁻¹).mono ?_
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  exact le_of_eq (by ring)

-- The two sums contribute s², exactly cancelled by the normalization.
private lemma grad_fit (h : ∀ i, VectorFits X A (fun u => Y u i)) {s : ℕ}
    (hs : 0 < s) (v : Lattice) :
    PairFits X (6*A) (fun u => grad (Y u) s v) := by
  let F := fun i j : ℕ => fun u => cell (Y u) (v+((i:ℤ),(j:ℤ)))
  have b := pair_sum (Finset.range s) (fun i u => ∑ j ∈ Finset.range s, F i j u)
    (fun i => pair_sum (Finset.range s) (F i) (fun _ => cell_fit h _))
  refine (b.smul ((s:ℝ)^2)⁻¹).mono ?_
  rw [Finset.card_range,abs_of_nonneg (by positivity : 0 ≤ ((s:ℝ)^2)⁻¹)]
  apply le_of_eq
  field_simp

private lemma test_fit (h : ∀ i, VectorFits X A (fun u => Y u i))
    {s : ℕ} (hs : 0 < s) {t : Patch → Plane × Plane} (ht : t ∈ tests s) :
    PairFits X (14*A) (fun u => t (Y u)) := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hi
  let Z := fun u => Y u ∘ turn i b
  have z (v) : VectorFits X A (fun u => Z u v) := h _
  rcases List.mem_append.mp hb with child|face
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp child
    refine ((grad_fit (Y := Z) z hs 0).sub
      (grad_fit (Y := Z) z (by omega : 0 < 2*s) (-(s:ℤ) • v))).mono ?_
    linarith only [(h 0 0).2.nonneg]
  split at face
  · rw [List.mem_singleton] at face
    subst t
    have a := (z (1,0)).sub (z 0)
    have b' := (z (0,1)).sub (z 0)
    have c := (z (-1,1)).sub (z 0)
    exact ((columns_fit a b').sub (columns_fit (b'.sub c) b')).mono (le_of_eq (by ring))
  simp at face

private lemma norm_square {F : Map → Plane} (h : VectorFits X A F) :
    Fits X (2*(2^8*(A*A))) (fun u => ‖F u‖^2) := by
  simp only [LJ.Local.norm_sq_coord,two_mul]
  exact (h 0).square.add (h 1).square

lemma test_arg {d k : ℕ} {R b : ℝ} (hr : 200704 ≤ R)
    (h : ∀ i j, polynomialArg X R d (fun u => Y u i j)) (hk : (2:ℝ)^k ≤ R^d)
    (hb : (R^d)⁻¹ ≤ b) (v : Lattice) {t : Patch → Plane × Plane} (ht : t ∈ tests (2^k)) :
    ∃ g : Fun, polynomialArg X R (6*d+1) g ∧
      ∀ u, √(g u) = √(2^k)*frob (t (fun w => Y u (v+w)))/b := by
  let Z := fun u w => Y u (v+w)
  let c := √((2:ℝ)^k)/b
  let G := fun u => t (Z u)
  have r : 1 ≤ R := by linarith
  have p : 0 < b := lt_of_lt_of_le (by positivity) hb
  have cn : 0 ≤ c := by unfold c; positivity
  have bound : c ≤ R^d * R^d := by
    have sq := (Real.sqrt_le_sqrt hk).trans
      (Real.sqrt_le_self_iff.mpr (.inr (one_le_pow₀ r)))
    rw [show c = √((2:ℝ)^k) * b⁻¹ from div_eq_mul_inv _ _]
    exact mul_le_mul sq ((le_abs_self _).trans (inv_bound r hb)) (by positivity) (by positivity)
  have a : PairFits X (14*R^d) G :=
    test_fit (Y := Z) (fun _ _ => h _ _) (by positivity) ht
  let g := fun u => c^2 * (‖(G u).1‖^2 + ‖(G u).2‖^2)
  refine ⟨g,(((norm_square a.1).add (norm_square a.2)).scale (c^2)).mono ?_,fun u => ?_⟩
  · rw [abs_of_nonneg (sq_nonneg c)]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ cn bound 2) (by positivity)).trans ?_
    rw [pow_succ R (6*d),Nat.mul_comm 6 d,pow_mul]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hr
      (by positivity : 0 ≤ (R^d)^6))
  change √(c^2 * (‖(G u).1‖^2 + ‖(G u).2‖^2)) = √(2^k)*frob (G u)/b
  rw [Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq cn,frob]
  unfold c
  ring

end Orient.Swap.Jet.Radial
