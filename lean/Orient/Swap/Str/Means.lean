import Orient.Swap.Str.Doubling
import Orient.Swap.Str.Price
import Orient.Swap.Str.Concentration

/-! Rectangular second moments in the single conditioning of §7.1.
Use a bound depending only on N_* and the full-field lower constant. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory LJ LJ.Local Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

variable {I J : Finset ℤ} {R h k N : ℕ}

lemma diameter {x y : ℤ} (b : Block h I) (hx : x ∈ I) (hy : y ∈ I) :
    (x-y).natAbs ≤ 2*h := by
  have sub : Finset.Icc (min x y) (max x y) ⊆ I := by
    intro i m
    obtain ⟨a,c⟩ := Finset.mem_Icc.mp m
    rcases le_total x y with l|l
    · exact b.connected _ hx _ hy _ (by omega) (by omega)
    exact b.connected _ hy _ hx _ (by omega) (by omega)
  have s := Finset.card_le_card sub
  rw [Int.card_Icc] at s
  have t : I.card ≤ 2*h := by exact_mod_cast b.upper
  omega

lemma doubles {u : ℕ} (small : h ≤ R) (big : R ≤ 2^u*h) :
    ∃ n ≤ u, R ≤ 2^n*h ∧ 2^n*h ≤ 2*R := by
  induction u with
  | zero => exact ⟨0,le_rfl,big,by simp; omega⟩
  | succ u ih =>
    by_cases e : R ≤ 2^u*h
    · obtain ⟨n,hn,r⟩ := ih e
      exact ⟨n,by omega,r⟩
    exact ⟨u+1,le_rfl,big,by rw [pow_succ',mul_assoc]; omega⟩

lemma log_level (N : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ k : ℕ,
    (495+4*((Nat.clog 2 (80*N) + 4*Nat.clog 2 (1+k) : ℕ):ℝ))^2 ≤ D*(1+k) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (grow 1 2)
  let C := Nat.clog 2 m
  let D := 495+4*(Nat.clog 2 (80*N):ℝ)
  have d : 0 ≤ D := by unfold D; positivity
  refine ⟨2*D^2+512*((C:ℝ)^2+1),by nlinarith [sq_nonneg (C:ℝ)],fun k => ?_⟩
  let n := Nat.clog 2 (1+k)
  have f : n^2 ≤ (C^2+1)*(1+k) := by
    by_cases hk : m ≤ 1+k
    · exact (Nat.pow_le_pow_left (by unfold n; omega : n ≤ 1+12*n) 2).trans
        ((by simpa using hm _ hk : (1+12*n)^2 ≤ 1+k).trans
          (Nat.le_mul_of_pos_left _ (by omega)))
    exact (Nat.pow_le_pow_left (Nat.clog_mono_right 2 (not_le.mp hk).le) 2).trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have t : (n:ℝ)^2 ≤ ((C:ℝ)^2+1)*(1+k) := by exact_mod_cast f
  push_cast
  change (495+4*((Nat.clog 2 (80*N):ℝ) + 4*n))^2 ≤  _
  unfold D at *
  linarith only [t,sq_nonneg ((495+4*(Nat.clog 2 (80*N):ℝ))-16*n),
    mul_nonneg (sq_nonneg (495+4*(Nat.clog 2 (80*N):ℝ))) (Nat.cast_nonneg (α := ℝ) k)]

def Dual (N : ℕ) (D : ℝ) :=
  1 ≤ D ∧ ∀ k : ℕ,
    (495+4*((Nat.clog 2 (80*N) + 4*Nat.clog 2 (1+k) : ℕ):ℝ))^2 ≤ D*(1+k)

lemma rectangle_dual {a : Params} {D : ℝ} {B : Finset Lattice} {j : ℕ} {both : Bool}
    (F : Coordinates a j (k+1) both) (hd : Dual a.Nstar D) (hb : B ∈ F.blocks)
    (z : Patch) :
    ‖mean B z‖^2 ≤ D*(1+(↑(k+1:ℕ):ℝ))*control (a.R j) z := by
  let R := a.R j
  let h := mesh a R (k+1)
  let m := Nat.clog 2 (80*a.Nstar)+4*Nat.clog 2 (1+(k+1))
  have hh : 0 < h := F.mesh_pos
  have small : h ≤ R := (mesh_le ..).trans (Nat.div_le_self _ _)
  have big : R ≤ 2^m*h := by
    have d : R ≤ 80*a.Nstar*(1+(k+1))^4*h := by exact_mod_cast (mesh_bounds F.mesh_pos).1
    refine d.trans (Nat.mul_le_mul_right _ ?_)
    unfold m
    rw [pow_add,mul_comm 4,pow_mul]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  obtain ⟨n,hn,lo,hi⟩ := doubles small big
  have bd : (495+4*(n:ℝ))^2 ≤ D*(1+(↑(k+1:ℕ):ℝ)) := by
    apply le_trans _ (hd.2 _)
    gcongr
  have s := F.partition.sub hb
  obtain ⟨I,J,rfl,x,y⟩ := F.partition.2.2 B hb
  have card : h^2 ≤ (I ×ˢ J).card := by
    rw [Finset.card_product,pow_two]
    exact Nat.mul_le_mul (by exact_mod_cast x.lower) (by exact_mod_cast y.lower)
  obtain ⟨p,hp⟩ := Finset.card_pos.mp ((pow_pos hh 2).trans_le card)
  have pp := (annulus_mem.mp (Finset.mem_filter.mp (strips_in _ (s hp))).1).2
  have dg : I ×ˢ J ⊆ around p (2*h) := by
    intro v hv
    obtain ⟨a,b⟩ := Finset.mem_product.mp hv
    obtain ⟨i,j⟩ := Finset.mem_product.mp hp
    exact around_iff.mpr (max_le (diameter x a i) (diameter y b j))
  exact (average_dual (hh.trans_le small) (by omega) hh dg card lo hi z).trans
    (mul_le_mul_of_nonneg_right bd (add_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

lemma means_sub (B : Finset Lattice) (x y : Patch) :
    mean B (x-y) = mean B x-mean B y := by
  simp only [mean,Pi.sub_apply,Finset.sum_sub_distrib,smul_sub]

variable {d : ℕ} {G : Gibbs d} {c v : ℝ}

lemma plane_mean (mt : MidpointTransport) (hc : 0 < c) (conv : G.Strong c)
    {f : Vec d → Plane} (m : Measurable f) (hf : ∀ i, Integrable (fun x => f x i) G.P)
    (center : ∀ i, (∫ x, f x i ∂G.P) = 0) (hv : 0 < v)
    (lip : ∀ x y, ‖f x-f y‖^2 ≤ v*‖x-y‖^2)
    {A : Set (Vec d)} (half : (1:ℝ)/2 ≤ G.P.real A) :
    (∫ x, ‖f x‖^2 ∂cond G.P A) ≤ 8*series 1*v/c := by
  have t (i) := G.variance mt hc conv (f := fun x => f x i) (by fun_prop) (hf i)
    (center i) hv (fun x y => by
      have s := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (f x-f y) i) 2
      rw [Real.norm_eq_abs,sq_abs,PiLp.sub_apply] at s
      exact s.trans (lip x y))
  have e : (fun x => ‖f x‖^2) = fun x => f x 0^2 + f x 1^2 := funext fun x => norm_sq_coord (f x)
  rw [e]
  refine (G.conditional_bound half ((t 0).1.add (t 1).1) (fun x => by
    change 0 ≤ f x 0^2 + f x 1^2; positivity)).trans ?_
  rw [integral_add' (t 0).1 (t 1).1]
  exact (mul_le_mul_of_nonneg_left (add_le_add (t 0).2 (t 1).2) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end Orient.Swap.Str
