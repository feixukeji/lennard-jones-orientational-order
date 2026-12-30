import Orient.Swap.Str.Layers

/-! The pure transfers and the joint marginal on the previous box.
Both the incoming patch and the fresh patch may be random. -/
noncomputable section
open Set Filter MeasureTheory Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

def exchange (R k : ℕ) (both : Bool) (x y : Patch) :=
  White.blend (sigma ∘ coord R k both) x y

variable {R k n : ℕ} {both : Bool} {v : Lattice}

lemma transferred (x y : Patch) (hw : 0 < width R k)
    (lo : both = true → (strip R k false).2 ≤ rad v)
    (hi : rad v < (strip R k true).1) : exchange R k both x y v = y v := by
  have e (s) : ((strip R k s).2:ℝ) = (strip R k s).1+(width R k:ℝ) := Nat.cast_add _ _
  have r : (rad v:ℝ)+1 ≤ (strip R k true).1 := by exact_mod_cast hi
  have c : coord R k both v = 1 := by
    rw [coord,div_eq_iff (by positivity),one_mul,ramp]
    rw [min_eq_left,max_eq_right (by positivity)]
    split
    next yes =>
      have d : ((strip R k false).2:ℝ) ≤ rad v := by exact_mod_cast lo yes
      exact le_min (by linarith [e true]) (by linarith [e false])
    linarith [e true]
  have s : sigma 1 = -1 := by norm_num [sigma,theta,denom]
  simp only [exchange,White.blend,Pi.smul_apply,Pi.add_apply,scale,Function.comp_apply,
    c,s,Pi.sub_apply]
  module

lemma kept (x y : Patch) (side : (strip R k true).2 ≤ rad v ∨
    (both = true ∧ rad v < (strip R k false).1)) :
    exchange R k both x y v = x v := by
  have c : coord R k both v = 0 := by
    rw [coord,ramp]
    rw [max_eq_left,zero_div]
    refine min_le_of_right_le ?_
    rcases side with d|⟨e,g⟩
    · have t : ((strip R k true).2:ℝ) ≤ rad v := by exact_mod_cast d
      split
      · exact min_le_of_left_le (by linarith)
      linarith
    have t : (rad v:ℝ)+1 ≤ (strip R k false).1 := by exact_mod_cast g
    rw [ite_eq_left e]
    exact min_le_of_right_le (by linarith)
  have s : sigma 0 = 1 := by norm_num [sigma,theta,denom]
  simp only [exchange,White.blend,Pi.smul_apply,Pi.add_apply,scale,Function.comp_apply,
    c,s,Pi.sub_apply]
  module

lemma exchange_region (x y : Patch) (hw : 0 < width R (n+1)) (both : Bool)
    (m : v ∈ region R n) : exchange R (n+1) both x y v = y v := by
  obtain ⟨_,low,high⟩ := Finset.mem_filter.mp m
  obtain ⟨_,i,o,_⟩ := bounds R n
  exact transferred x y hw (by omega) (by omega)

lemma exchange_inside (x y : Patch) (hw : 0 < width R (n+1)) (both : Bool) :
    Run.mask (· < 2*R) (exchange R (n+1) both x y) =
      Run.mask (· < 2*R) (if both then x else y) := by
  obtain ⟨a,_,o,_⟩ := bounds R n
  funext i
  simp only [Run.mask]
  split
  · cases both
    · exact transferred x y hw (by simp) (by omega)
    exact kept x y (Or.inr ⟨rfl,by omega⟩)
  rfl

lemma exchange_outside (x y : Patch) (R n : ℕ) (both : Bool) :
    Run.mask (fun r => 9*R ≤ 2*r) (exchange R (n+1) both x y) =
      Run.mask (fun r => 9*R ≤ 2*r) x := by
  have h := depth_small R (n+1)
  rw [depth_succ] at h
  have k := (bounds R n).2.2.1
  have t : (strip R (n+1) true).2 = (strip R (n+1) true).1+width R (n+1) := rfl
  funext i
  simp only [Run.mask]
  split
  · exact kept x y (Or.inl (by omega))
  rfl

lemma exchanged_cut (x y : Patch) (hw : 0 < width R (n+1)) (both : Bool) :
    cut (region R n) (exchange R (n+1) both x y) = cut (region R n) y := by
  funext v
  unfold cut
  split
  · exact exchange_region x y hw both (by assumption)
  rfl

lemma cut_sub {V W : Finset Lattice} (s : V ⊆ W) (x : Patch) :
    cut V (cut W x) = cut V x := by
  funext i
  by_cases h : i ∈ V
  · simp [cut,h,s h]
  simp [cut,h]

theorem double_transfer (x y z : Patch) (h₁ : 0 < width R (n+2)) (h₂ : 0 < width R (n+1)) :
    let mid := exchange R (n+2) false y x
    cut (strips R (n+1) true) mid = cut (strips R (n+1) true) x ∧
    cut (region R n) (exchange R (n+1) true z mid) = cut (region R n) x := by
  intro mid
  have e := exchanged_cut y x h₁ false
  have sub {V} (s : V ⊆ region R (n+1)) : cut V mid = cut V x :=
    (cut_sub s mid).symm.trans ((congrArg (cut V) e).trans (cut_sub s x))
  exact ⟨sub (strips_in true),(exchanged_cut z mid h₂ true).trans (sub (region_mono n.le_succ))⟩

/-- This version also allows the second operation to live on a new
probability space after conditional resampling. -/
theorem source_marginal {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} (x y : A → Patch) (mid z : B → Patch)
    (h₁ : 0 < width R (n+2)) (h₂ : 0 < width R (n+1))
    (resample : ν.map (cut (region R n) ∘ mid) =
      μ.map (fun a => cut (region R n) (exchange R (n+2) false (y a) (x a)))) :
    ν.map (fun b => cut (region R n) (exchange R (n+1) true (z b) (mid b))) =
      μ.map (cut (region R n) ∘ x) := by
  simp_rw [exchanged_cut _ _ h₂ true]
  refine resample.trans ?_
  refine congrArg (fun f => μ.map f) (funext fun a => ?_)
  have s := region_mono (R := R) n.le_succ
  rw [← cut_sub s (exchange R (n+2) false (y a) (x a)),exchanged_cut _ _ h₁,cut_sub s]
  rfl

end Orient.Swap.Str
