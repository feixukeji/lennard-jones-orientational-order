import Orient.Rec.Fibre.Signals

/-! Geometry of an individual selected patch at the conditional mean. -/
noncomputable section
open LJ LJ.Local Set Filter MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {ℓ l q τ ε : ℝ} {x : Plane} {f : Fin 6 → Plane} {T : Plane → Plane}

lemma drift_spokes (d : Frozen ℓ l q τ) (he : ε ≤ 1/1000) (h : Spokes l x f 0.003)
    (t : ∀ i, ‖(T (f i)-T x)-(f i-x)‖ ≤ ε*‖f i-x‖) :
    Spokes ℓ (T x) (T ∘ f) 0.01 := by
  have a (i) : dist (T (f i)-T x) (f i-x) ≤ 0.002*ℓ := by
    rw [dist_eq_norm]
    exact (t i).trans (by
      linarith [(abs_le.mp (h.length i)).2,mul_le_mul_of_nonneg_right he (norm_nonneg (f i-x)),
        d.bounds.2,d.pos])
  constructor
  · intro i
    have u := a i
    rw [dist_eq_norm] at u
    rw [Function.comp_apply,abs_le]
    have v := abs_le.mp ((abs_norm_sub_norm_le _ _).trans u)
    have w := abs_le.mp (h.length i)
    constructor <;> linarith [d.bounds.1,d.bounds.2,d.pos]
  intro i
  simp only [Function.comp_apply,← dist_eq_norm]
  refine (dist_triangle _ (f (i+1)-x) _).trans ((add_le_add (a _) (dist_triangle _ (rot6 (f i-x)) _)).trans ?_)
  rw [rot6.isometry.dist_eq,dist_comm (f i-x)]
  have st := h.step i
  rw [← dist_eq_norm] at st
  linarith [a i,d.bounds.2,d.pos]

lemma cyclic_of_short {S : Set Plane} (hl : 0 < ℓ) (hg : Good ℓ q S x)
    (hq : q ≤ 1/1000) (h : Spokes ℓ x f 0.01) (m : ∀ i, f i ∈ S) : Cyclic ℓ q S x f := by
  obtain ⟨g,_,_,a,t⟩ := hg.2
  have p := (abs_nonneg _).trans (t 0).1
  have n (i) : near ℓ x (f i) := by
    have e := abs_le.mp (h.length i)
    exact ⟨fun w => by rw [w,sub_self,norm_zero] at e; linarith,by linarith⟩
  obtain ⟨j,hj⟩ := a _ (m 0) (n 0)
  let F := fun i => g (j+i)
  have eq : f = F := by
    have u : Spokes ℓ x F 0.01 := (spokes_of_err (f := F) hl p (by linarith) (fun i => by
      unfold F; rw [← add_assoc]; exact t _)).weaken hl
    refine funext (h.agree u hl (fun i => ?_) 0 (by simp [F,hj]))
    obtain ⟨l,e⟩ := a _ (m i) (n i)
    exact ⟨l-j,by simp [F,e]⟩
  rw [eq]
  constructor
  · intro y hy ny
    obtain ⟨i,e⟩ := a _ hy ny
    exact ⟨i-j,by simp [F,e]⟩
  intro i
  unfold F
  rw [← add_assoc]
  exact t _

def Defect (P : Patch) (ℓ : ℝ) (v : Lattice) (e : ℝ) :=
  0 ≤ e ∧ ∀ i, |‖P (v+eu i)-P v‖-ℓ| ≤ 2*e*ℓ ∧
    ‖(P (v+eu (i+1))-P v)-rot6 (P (v+eu i)-P v)‖ ≤ 2*e*ℓ

variable {r : Run} {j : ℕ} {p : Period} {Y : Cloud} {P : Patch}

lemma defect_error (hl : 0 < r.spacing j) (ha : r.a.analytic ≤ 1/1000)
    {v : Lattice} (h : Spokes (r.spacing j) (P v) (fan P v) 0.01)
    (m : P v ∈ support p Y) (m' : ∀ i, fan P v i ∈ support p Y) :
    ∃ e, Defect P (r.spacing j) v e ∧ e^2 = errorAt r j p Y (p.wrap (P v)) := by
  unfold errorAt
  split
  next g =>
    let A := {t | Good (r.spacing j) t (support p Y) (p.wrap (P v))}
    have sub (t) (ht : t ∈ A) : 0 ≤ t := by
      obtain ⟨_,_,_,_,_,u⟩ := ht
      exact (abs_nonneg _).trans (u 0).1
    have ne : A.Nonempty := ⟨_,g⟩
    have lo := le_csInf ne sub
    have hi : sInf A ≤ r.a.analytic := csInf_le ⟨0,fun t => sub t⟩ g
    have c := cyclic_of_short hl (unwrapped_good m g) ha h m'
    have b (i) : err (r.spacing j) (P (v+eu i)-P v) ≤ sInf A ∧
        err (r.spacing j) (P (v+eu (i+1))-P (v+eu i)) ≤ sInf A := by
      have u (t) (ht : t ∈ A) : err (r.spacing j) (P (v+eu i)-P v) ≤ t ∧
          err (r.spacing j) (P (v+eu (i+1))-P (v+eu i)) ≤ t := by
        by_cases e : t ≤ r.a.analytic
        · have a := (cyclic_of_short hl (unwrapped_good (q := t) m ht) (e.trans ha) h m').2 i
          exact ⟨a.1,a.2.1⟩
        exact ⟨(c.2 i).1.trans (le_of_not_ge e),(c.2 i).2.1.trans (le_of_not_ge e)⟩
      exact ⟨le_csInf ne fun t ht => (u t ht).1,le_csInf ne fun t ht => (u t ht).2⟩
    refine ⟨sInf A,⟨lo,fun i => ⟨(err_len hl (b i).1).trans ?_,?_⟩⟩,rfl⟩
    · linarith [mul_nonneg lo hl.le]
    apply (hex_step hl lo (by linarith) (err_sq hl (b i).1) (err_sq hl (b (i+1)).1)
      (by rw [sub_sub_sub_cancel_right]; exact err_sq hl (b i).2) (c.2 i).2.2).trans
    linarith [mul_nonneg lo hl.le]
  refine ⟨1,⟨zero_le_one,fun i => ⟨(h.length i).trans (by linarith),(h.step i).trans
    (by linarith)⟩⟩,one_pow _⟩

def Measured (ℓ : ℝ) (s : ℕ) (P : Patch) (E : ℝ) :=
  ∃ e : Lattice → ℝ, (∀ v ∈ ball (4*s), Defect P ℓ v (e v)) ∧
    (∑ v ∈ ball (4*s), e v ^ 2) ≤ E

def patchError (r : Run) (j : ℕ) (p : Period) (Y : Cloud) (x : Plane) (k : ℕ) :=
  ∑ z ∈ Y, if reaches r j p z.1 (x,k) then errorAt r j p Y z.1 else 0

lemma error_nonneg (r : Run) (j : ℕ) (p : Period) (Y : Cloud) (x : Plane) :
    0 ≤ errorAt r j p Y x := by unfold errorAt; split <;> positivity

lemma measured {s : ℕ} (hl : 0 < r.spacing j) (ha : r.a.analytic ≤ 1/1000)
    (mem : ∀ i ∈ ball (4*s+1), P i ∈ support p Y)
    (h : ∀ i ∈ ball (4*s), Spokes (r.spacing j) (P i) (fan P i) 0.01)
    (inj : InjOn (p.wrap ∘ P) ↑(ball (4*s)))
    {x k} (dom : x ∈ p.domain) (sz : s = 2^k)
    (dist : ∀ i ∈ ball (4*s), ‖P i-x‖ < 16*(2^k*r.spacing j)) :
    Measured (r.spacing j) s P (patchError r j p Y x k) := by
  subst s
  have a (i) (hi : i ∈ ball (4*2^k)) := mem i (in_ball.mpr (Nat.le_succ_of_le (in_ball.mp hi)))
  choose! e t eq using fun i hi =>
    defect_error hl ha (h i hi) (a i hi) (fun w => mem _ (step_mem hi w))
  choose! z mz ez using fun i hi => support_wrap (a i hi)
  have sub : (ball (4*2^k)).image z ⊆ Y := Finset.image_subset_iff.mpr mz
  have iz : InjOn z ↑(ball (4*2^k)) := fun i hi j hj u => inj hi hj
    ((ez i hi).symm.trans ((congrArg Prod.fst u).trans (ez j hj)))
  refine ⟨e,t,?_⟩
  unfold patchError
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ =>
    by split; exact error_nonneg _ _ _ _ _; exact le_rfl)
  rw [Finset.sum_image iz]
  apply Finset.sum_le_sum
  intro i hi
  have b : reaches r j p (z i).1 (x,k) := by
    unfold reaches
    dsimp only
    rw [ez i hi,p.sep_symm,← p.wrap_eq dom,p.sep_wrap]
    exact (p.sep_le_norm _ _).trans_lt (dist _ hi)
  rw [ite_eq_left b,ez i hi,eq i hi]

end Orient.Rec.Fibre
