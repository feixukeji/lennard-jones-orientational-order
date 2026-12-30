import Orient.Evo.Period

/-! Packing bounds for the energy and the number of particles in a period.
The energy bound treats all images, including the images of the root. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo

variable {p : Period} {η : ℝ}

lemma card_bound (p : Period) (hη : 0 < η) : ∃ N : ℝ, 0 ≤ N ∧ ∀ X : Cloud,
    separated p η X → (∀ x ∈ X, x.1 ∈ p.domain) → (X.card : ℝ) ≤ N := by
  obtain ⟨K,hK,_,_,cnt⟩ := packing_all hη
  let r := ‖p.shift (1,0)‖ + ‖p.shift (0,1)‖
  refine ⟨K * (1+r^2)^2,by positivity,fun X h d => cnt X Prod.fst ?_ 0 r
    (by unfold r; positivity) ?_⟩
  · intro x hx y hy n
    simpa only [p.shift_zero,add_zero] using (h x hx y hy n).le.trans (p.sep_le _ _ 0)
  intro x hx
  obtain ⟨s,hs,t,ht,e⟩ := d x hx
  rw [sub_zero,e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hs.1,Real.norm_of_nonneg ht.1]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hs.2.le)
    (mul_le_of_le_one_left (norm_nonneg _) ht.2.le)

lemma insertion_bound {b L : ℝ} {V : Correction} (hp : L ≤ p.L)
    (h : opBound η L V 1 b false) {X : Cloud} (hx : separated p η X)
    (d : ∀ x ∈ X, x.1 ∈ p.domain) {a : Plane × Bits} (ha : a ∈ X) :
    |V p X - V p (X.erase a)| ≤ b := by
  let e := X.equivFin.symm
  let x := fun i => (e i).val.1
  let σ := fun i => (e i).val.2
  let i := e.symm ⟨a,ha⟩
  let o := fun _ : Fin 1 => ((i,none) : Op X.card)
  have sep : allowed η p x o :=
    ⟨fun u v ne => hx _ (e u).property _ (e v).property
      (fun eq => ne (e.injective (Subtype.ext eq))),fun _ _ n => (n (Subsingleton.elim _ _)).elim⟩
  have u := h p hp X.card x σ o sep
  have t : tree p x o = 1 := by
    rw [tree,Fintype.sum_unique,Fintype.prod_unique]
    simp [Subsingleton.elim (default : Fin 1) 0,show (default : Fin 1 → Fin 1) = id from
      Subsingleton.elim _ _]
  have w : (fun j => (rep (some p) (x j),σ j)) = fun j => (e j).val := by
    funext j
    exact Prod.ext (p.wrap_of_mem (d _ (e j).property)) rfl
  have all : Finset.univ.image (fun j => (e j).val) = X := by
    ext y
    rw [Finset.mem_image]
    exact ⟨fun ⟨v,_,eq⟩ => eq ▸ (e v).property,
      fun h => ⟨e.symm ⟨y,h⟩,Finset.mem_univ _,by simp⟩⟩
  have inj : Function.Injective (fun j => (e j).val) :=
    fun _ _ eq => e.injective (Subtype.ext eq)
  rw [t,mul_one,List.ofFn_succ,List.ofFn_zero] at u
  simpa only [o,mixed,sector,w,Finset.image_erase inj,all,i,Equiv.apply_symm_apply] using u

lemma correction_bound {b L : ℝ} {V : Correction} (hp : L ≤ p.L)
    (h : opBound η L V 1 b false) (z : V p ∅ = 0) {X : Cloud} (hx : separated p η X)
    (d : ∀ x ∈ X, x.1 ∈ p.domain) : |V p X| ≤ X.card * b := by
  induction X using Finset.induction_on with
  | empty => simp [z]
  | @insert a X ha ih =>
    have sub (x) (h : x ∈ X) : x ∈ insert a X := Finset.mem_insert_of_mem h
    have h₁ := ih (fun u hu v hv => hx u (sub _ hu) v (sub _ hv)) (fun x h => d _ (sub _ h))
    have h₂ := insertion_bound hp h hx d (Finset.mem_insert_self a X)
    rw [Finset.erase_insert ha] at h₂
    rw [Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    linarith [(abs_sub_abs_le_abs_sub _ _).trans h₂]

private lemma decay (w : Window) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, ρ ≤ d → -Gen.V w.m w.n d ≤ C * ((1+d^2)^3)⁻¹ := by
  have n : 0 < w.n := by linarith [w.hn]
  have m := n.trans w.hm
  have mn := sub_pos.mpr w.hm
  let A := 8*(1+ρ^(-w.n))
  have a : 0 < A := by unfold A; positivity
  refine ⟨w.m/(w.m-w.n)*A,by positivity,fun d hd => ?_⟩
  have dp := hρ.trans_le hd
  have e : d^(-w.n)*(1+d^2)^3 ≤ A := by
    rcases le_total d 1 with h|h
    · have q := Real.rpow_le_rpow_of_nonpos hρ hd (neg_nonpos.mpr n.le)
      have l : (1+d^2)^3 ≤ 8 := by
        exact (pow_le_pow_left₀ (by positivity) (show 1+d^2 ≤ 2 by nlinarith) 3).trans (by norm_num)
      exact (mul_le_mul q l (by positivity) (by positivity)).trans (by unfold A; linarith)
    · have l : (1+d^2)^3 ≤ (2*d^2)^3 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) _
      have u : d^(-w.n) ≤ (d^6)⁻¹ := by
        rw [← Real.rpow_natCast,← Real.rpow_neg dp.le]
        exact Real.rpow_le_rpow_of_exponent_le h (by norm_num; linarith [w.hn])
      refine (mul_le_mul u l (by positivity) (by positivity)).trans ?_
      rw [show (2*d^2)^3 = d^6*8 by ring,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
      unfold A
      linarith [show 0 ≤ ρ^(-w.n) by positivity]
  have g : d^(-w.n) ≤ A * ((1+d^2)^3)⁻¹ := (le_div_iff₀ (by positivity)).mpr e |>.trans_eq
    (div_eq_mul_inv _ _)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (by positivity))
  rw [Gen.V,← neg_div,div_mul_eq_mul_div]
  have np := mul_pos n (Real.rpow_pos_of_pos dp (-w.m))
  exact div_le_div_of_nonneg_right (by linarith) mn.le

def distinct (p : Period) (η : ℝ) (S : Config) :=
  ∀ x ∈ p.central S, ∀ y ∈ p.central S, x ≠ y → η < sepDist p x y

lemma distinct_points {X : Cloud} (h : separated p η X) : distinct p η (points X) := by
  rintro _ ⟨⟨x,hx,rfl⟩,_⟩ _ ⟨⟨y,hy,rfl⟩,_⟩ n
  exact h x hx y hy (fun e => n (congrArg Prod.fst e))

lemma images {S : Config} (h : distinct p η S)
    (u v : p.central S × Lattice) (ne : u ≠ v) :
    min η p.L ≤ ‖(u.1.val + p.shift u.2) - (v.1.val + p.shift v.2)‖ := by
  rw [add_sub_add_comm,← p.shift_sub]
  by_cases e : u.1.val = v.1.val
  · have hv : u.2-v.2 ≠ 0 := sub_ne_zero.mpr (fun g => ne (Prod.ext (Subtype.ext e) g))
    rw [e,sub_self,zero_add,Period.shift,LinearIsometryEquiv.norm_map]
    refine (min_le_right _ _).trans (le_of_sq_le_sq ?_ (norm_nonneg _))
    rw [norm_triPoint_sq]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_hexNat ⟨_,hv⟩)
  exact (min_le_left _ _).trans ((h _ u.1.property _ v.1.property e).le.trans (p.sep_le _ _ _))

lemma energy_lower (w : Window) (p : Period) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S, distinct p η S →
      -p.energy w.m w.n S ≤ C * (p.central S).ncard := by
  have hr := lt_min hη p.pos
  obtain ⟨K,k,b,_,_⟩ := packing_all hr
  obtain ⟨C,c,e⟩ := decay w hr
  refine ⟨1/2*(C*K),by positivity,fun S h => ?_⟩
  let _ := (p.central_finite S).fintype
  unfold Period.energy
  rw [← mul_neg,← tsum_neg,tsum_fintype,mul_assoc,mul_comm (C*K),← fintypeCard_eq_ncard,
    ← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
  rw [← tsum_neg]
  apply tsum_le_of_sum_le' (by positivity)
  intro T
  let y := fun u : {a : p.central S × Lattice // a ≠ (x,0)} =>
    u.val.1.val + p.shift u.val.2
  have a : Sep (min η p.L) y T :=
    fun i _ j _ n => images h _ _ (fun g => n (Subtype.ext g))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b T y a x.val) c.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have q := images h i.val (x,0) i.property
  change min η p.L ≤ ‖y i - (x.val+p.shift 0)‖ at q
  rw [p.shift_zero,add_zero] at q
  rw [norm_sub_rev]
  exact e _ q

end Orient.Evo
