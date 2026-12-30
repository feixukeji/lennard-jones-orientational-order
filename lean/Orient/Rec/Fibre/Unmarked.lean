import Orient.Rec.Fibre.Walls
import Orient.Rec.Fibre.Gradient
import Orient.Design.Walls

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {p : Period} {j k : ℕ} {X : Cloud} {x : Plane}

lemma marked_close (hx : r.admissible j p X) (hk : 100*2^k ≤ r.a.M j)
    {u} (hu : u ∈ X)
    (test : if k ≤ r.a.topBit j then k ∈ u.2 else
      100*2^k ≤ r.a.M j ∧ extra r j p X k u.1) :
    ∃ y ∈ fixed r j p X, sepDist p u.1 y ≤ 4*2^k*r.spacing j := by
  let M := r.a.M j
  let n := M/2^k
  let idx := Record.cellIndex p n
  let A := X.filter fun x => if k ≤ r.a.topBit j then k ∈ x.2 else
    100*2^k ≤ M ∧ extra r j p X k x.1
  have t : 2^k ≤ M := by unfold M; omega
  obtain ⟨w,hw,hm⟩ := (A.filter (fun w => idx u.1 = idx w.1)).exists_min_image
    (fun z => key z.1) ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu,test⟩,rfl⟩⟩
  obtain ⟨m,e⟩ := Finset.mem_filter.mp hw
  have sel : (w.1,k) ∈ selections r j p X := by
    refine Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_log_of_pow_le (by decide) t)),Finset.mem_image.mpr
      ⟨w,Finset.mem_filter.mpr ⟨m,fun z hz eq => hm z (Finset.mem_filter.mpr
        ⟨hz,e.trans eq⟩)⟩,rfl⟩⟩
  have hn : 0 < n := Nat.div_pos t (by positivity)
  have bound : M ≤ 2*n*2^k := by
    have l := Nat.mod_lt M (by positivity : 0 < 2^k)
    have q : M % 2^k + 2^k*n = M := Nat.mod_add_div _ _
    have g := Nat.le_mul_of_pos_right (2^k) hn
    rw [show 2*n*2^k = 2*(2^k*n) by ring]
    omega
  refine ⟨_,selected_fixed sel,(p.sep_le_norm _ _).trans ((p.same_cell hn e).trans ?_)⟩
  rw [hx.1,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h : (M:ℝ) ≤ 2*n*2^k := by exact_mod_cast bound
  change 2*((M:ℝ)*_) ≤ _
  linarith [mul_le_mul_of_nonneg_right h (spacing_pos hx).le]

def Remote (r : Run) (j : ℕ) (p : Period) (X : Cloud) (x : Plane) (k : ℕ) :=
  100*2^k ≤ r.a.M j ∧ ∀ y ∈ fixed r j p X, 40*2^k*r.spacing j < sepDist p x y

lemma Remote.good (h : Remote r j p X x k) (hx : r.admissible j p X)
    {y} (hy : y ∈ support p X) (d : ‖y-p.wrap x‖ ≤ 40*2^k*r.spacing j) :
    Good (r.spacing j) (r.a.tol j) (support p X) y := by
  apply unwrapped_good hy
  obtain ⟨u,m,e⟩ := support_wrap hy
  rw [← e]
  by_contra bad
  have a : u.1 ∈ fixed r j p X := pin_failure hx (selections_ok (γ := 1) hx) _ m bad
  have t := h.2 _ a
  rw [e,p.sep_symm,← p.sep_wrap (p.wrap y) x,p.wrap_eq (p.wrap_spec _).1,
    ← p.wrap_eq (p.wrap_spec x).1,p.sep_wrap] at t
  exact t.not_ge ((p.sep_le_norm _ _).trans d)

lemma Frame.distance {S : Set Plane} {l : ℝ} {s : ℕ} {P : Patch}
    (g : Frame S l s P) (hl : 0 < l) (v) (hv : v ∈ ball (4*s+1)) :
    ‖P v-P 0‖ ≤ 2*l*hex v := by
  rw [in_ball] at hv
  generalize e : hex v = n at hv ⊢
  induction n generalizing v with
  | zero => rw [hex_zero e]; simp
  | succ n ih =>
    obtain ⟨w,hw,i,rfl⟩ := predecessor e
    have ew : hex w = n := by
      have t := hex_add w (eu i)
      rw [e,Rigid.hex_one.mpr (show ∃ k, eu i = eu k from ⟨_,rfl⟩)] at t
      have := in_ball.mp hw
      omega
    have u := ih w ew (by omega)
    have t := (abs_le.mp ((g.spokes w (in_ball.mpr (by omega))).length i)).2
    unfold fan at t
    rw [Nat.cast_succ]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (P w) _).trans (by linarith)

def spacingAt (r : Run) (j k : ℕ) :=
  if k ≤ r.a.topBit j then r.spacing (birth r.a k) else r.spacing j

structure Ready (r : Run) (j : ℕ) : Prop where
  valid : r.a.Valid
  spaced : r.Spaced j
  int : Interior r.a
  eqG : r.gate = gate r.a r.spacing
  eqC : r.contrasts = contrasts r.a r.spacing

lemma Ready.frozen (R : Ready r j) (hx : r.admissible j p X) (k : ℕ) :
    Frozen (r.spacing j) (spacingAt r j k) (r.a.tol j) r.a.τ := by
  have t := R.valid.2.2.2.2.2.2.1
  have l := spacing_pos hx
  unfold spacingAt
  split
  next h => exact frozen_spacing R.spaced t R.int.2.2.1 R.int.2.2.2.1 l h
  exact ⟨l,t,R.int.2.2.1,(tol_bounds t j).1,(tol_bounds t j).2,by rw [div_self l.ne',sub_self,abs_zero]; positivity⟩

theorem remote_quiet (R : Ready r j) (hx : r.admissible j p X) (m : x ∈ support p X)
    (h : Remote r j p X x k) {P : Patch}
    (A : Frame (support p X) (spacingAt r j k) (2^k) P) (c : P 0 = x) : Quiet r.a.b k P := by
  let S := support p X
  let l := spacingAt r j k
  let s : ℕ := 2^k
  let Y := chart S l r.a.τ (p.wrap x) s
  obtain ⟨u,hu,eu⟩ := support_wrap m
  have w : p.wrap x ∈ S := mem_iUnion₂.mpr
    ⟨_,⟨⟨u,hu,eu⟩,(p.wrap_spec _).1⟩,0,by simp⟩
  have d := R.frozen hx k
  have gateY : gateOn S l r.a.τ (p.wrap x) s = 1 :=
    R.int.2.2.2.2 j (p.lift (points X)) _ _ (one_le_pow₀ (by decide)) _ _ d w
      (fun _ my t => h.good hx my (by simpa using t))
  obtain ⟨my,fy⟩ := chart_of_gate d.positive d.tau d.small
    (show 0 < gateOn S l r.a.τ (p.wrap x) s by rw [gateY]; exact zero_lt_one)
  have B : Frame S l s Y := frame_of_factor d.positive d.tau d.small my fy.ne'
  have q : ∀ t ∈ lengths Y 0 k, Real.sqrt (2^k)*t ≤ r.a.b := by
    intro t ht
    by_contra! bad
    have test : if k ≤ r.a.topBit j then k ∈ u.2 else
        100*2^k ≤ r.a.M j ∧ extra r j p X k u.1 := by
      split
      next hk =>
        by_contra hn
        have g : r.gate p X u.1 k = 1 := by
          rw [R.eqG,gate,eu]
          unfold l spacingAt at gateY
          rw [ite_eq_left hk] at gateY
          exact gateY
        have f : t ∈ r.contrasts p X u.1 k := by
          rw [R.eqC,contrasts,eu]
          unfold Y l spacingAt at ht
          rw [ite_eq_left hk] at ht
          exact ht
        have a := strict hu hk g hn hx.2.2.1 (Real.sqrt (2^k)*t/r.a.b) (List.mem_map_of_mem f)
        exact bad.not_ge (le_of_lt ((div_lt_one R.valid.2.2.2.2.2.2.2.1).mp a))
      next hk =>
        rw [eu]
        have el : l = r.spacing j := ite_eq_right hk
        refine ⟨h.1,?_⟩
        unfold extra
        rw [← el]
        refine ⟨fy,fun v hv => ?_,t,ht,by simpa using bad⟩
        rw [el]
        have iv := in_ball.mpr (Nat.le_succ_of_le (in_ball.mp hv))
        have t := B.distance d.positive _ iv
        change ‖Y v-Y 0‖ ≤ 2*l*hex v at t
        rw [show Y 0 = p.wrap x from my.1,el] at t
        have b : (hex v:ℝ) ≤ 4*2^k := by exact_mod_cast in_ball.mp hv
        have hl := spacing_pos hx
        apply h.good hx (by rw [← el]; exact B.mem v iv)
        rw [← el] at t ⊢
        have pl : 0 < l := d.positive
        linarith [mul_le_mul_of_nonneg_left b pl.le,show (0:ℝ) < l*2^k by positivity]
    obtain ⟨y,hy,e⟩ := marked_close hx h.1 hu test
    rw [eu,← p.wrap_eq (fixed_domain hx hy),p.sep_wrap] at e
    have hl := spacing_pos hx
    linarith [h.2 _ hy,show (0:ℝ) < 2^k*r.spacing j by positivity]
  obtain ⟨v,hv⟩ := (p.wrap_spec x).2
  let T := fun y => y-p.shift v
  have mt : MapsTo T S S := by
    intro y hy
    obtain ⟨z,hz,i,rfl⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨z,hz,i-v,by change p.shift (i-v)+z = p.shift i+z-p.shift v; rw [p.shift_sub]; abel⟩
  have e : T (P 0) = Y 0 := by rw [c,show Y 0 = _ from my.1]; exact sub_eq_iff_eq_add.mpr hv
  obtain ⟨a,t⟩ := frame_transport d.positive (by norm_num : (0:ℝ) ≤ 1/1000) mt
    (by intros; simp [T]) A B e
  have perm := tests_perm (X := P) (Y := Y) (z := p.shift v) (s := 2^k) (one_le_pow₀ (by decide)) a
    fun _ hi => sub_eq_iff_eq_add.mp (t _ (in_ball.mpr (Nat.le_succ_of_le (in_ball.mp hi))))
  intro f hf
  apply q
  unfold lengths
  simp only [zero_add]
  obtain ⟨g,hg,e⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map_of_mem hf))
  exact List.mem_map.mpr ⟨g,hg,congrArg frob e⟩

end Orient.Rec.Fibre
