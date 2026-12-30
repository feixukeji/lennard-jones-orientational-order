import Order.PairScale

/-! When the spacing varies, dividing an affine displacement by the
spacing still gives a straight line, with a fractional linear change of
parameter. The acceleration term also enters the product cutoff. -/
noncomputable section
open LJ Filter Topology
namespace Orient.Vib.Mod

def clock (b t : ℝ) := t/(1+t*b)

lemma clock_near (b : ℝ) : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1+t*b :=
  (show ContinuousAt (fun t => 1+t*b) (0:ℝ) by fun_prop).eventually (lt_mem_nhds (by simp))

lemma clock_line (b : ℝ) : Line (clock b) 1 (-2*b) := by
  have c (t : ℝ) : HasDerivAt (fun u => 1+u*b) b t := by
    simpa using ((hasDerivAt_id' t).mul_const b).const_add 1
  have der : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (clock b) (1/(1+t*b)^2) t := by
    filter_upwards [clock_near b] with t ht
    convert (hasDerivAt_id' t).div (c t) ht.ne' using 1
    · rfl
    ring
  refine ⟨der.mono fun _ h => h.differentiableAt,by simpa using der.self_of_nhds,?_⟩
  have p := (hasDerivAt_const (0:ℝ) (1:ℝ)).div ((c 0).pow 2) (by norm_num)
  refine HasDerivAt.congr_of_eventuallyEq ?_ (der.mono fun _ h => h.deriv)
  convert p using 1
  norm_num

lemma Line.clock {f : ℝ → ℝ} {d e : ℝ} (l : Line f d e) (b : ℝ) :
    Line (fun t => f (Mod.clock b t)) d (e-2*b*d) := by
  have t := clock_line b
  have z : Mod.clock b 0 = 0 := by simp [Mod.clock]
  have cont := t.first.continuousAt
  rw [ContinuousAt,z] at cont
  have chain : ∀ᶠ s : ℝ in 𝓝 0, HasDerivAt (fun r => f (Mod.clock b r))
      (deriv f (Mod.clock b s)*deriv (Mod.clock b) s) s :=
    ((cont.eventually l.near).and t.near).mono fun s hs =>
      hs.1.hasDerivAt.comp s hs.2.hasDerivAt
  refine ⟨chain.mono fun _ h => h.differentiableAt,?_,?_⟩
  · simpa only [z,l.first.deriv,t.first.deriv,mul_one] using chain.self_of_nhds
  have a := (l.second.comp_of_eq 0 t.first z.symm).mul t.second
  rw [Function.comp_apply,z,l.first.deriv,t.first.deriv,mul_one,mul_one,
    show e+d*(-2*b) = e-2*b*d by ring] at a
  exact a.congr_of_eventuallyEq (chain.mono fun _ h => h.deriv)

lemma rescaled_ray {E : Type} [AddCommGroup E] [Module ℝ E] (u v : E)
    {x : ℝ} (hx : 0 < x) (s h : ℝ) :
    (fun t : ℝ => (s/(x+t*h)) • (u+t • v)) =ᶠ[𝓝 0]
      fun t => (s/x) • u + clock (h/x) t • ((s/x) • (v-(h/x) • u)) := by
  filter_upwards [clock_near (h/x)] with t ht
  have pos : 0 < x+t*h := by
    have e := mul_pos ht hx
    rwa [add_mul,one_mul,mul_assoc,div_mul_cancel₀ _ hx.ne'] at e
  have a : s/(x+t*h)*t = clock (h/x) t*(s/x) := by
    unfold clock
    field_simp
  have b : s/(x+t*h) = s/x - s/(x+t*h)*t*(h/x) := by
    field_simp
    ring
  rw [smul_add,smul_smul,smul_smul,← a,smul_sub,smul_smul,← add_sub_assoc,
    add_sub_right_comm,← sub_smul,← b]

end Orient.Vib.Mod
