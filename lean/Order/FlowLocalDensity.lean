import Order.FlowLocalExit

/-! Locality of the actual refill density. The exterior appears in the
retention average and in the factors of gamma, even after fixing a patch. -/
noncomputable section
open LJ Set
open scoped Classical ENNReal
namespace Orient.Evo.FlowLocal
open Concrete Swap

variable {a : Params} {U : Correction} {j k : ℕ} {p : Period} {z : Plane}
  {C E A : Cloud} {f : Patch}

private lemma trim_up (h : Pair a j p z C E) (q : Data a U j p) (G : Cloud → ℝ) :
    let P := fun x : Plane × Bits => cap (3*K₀ a*a.R j) ‖x.1-z‖
    average (up p z C) P G = average (up p z C ∩ up p z E) P G := by
  intro P
  apply Low.avg_trim Finset.inter_subset_left
  intro x hx out
  by_contra on'
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  have k := zero_lt_one.trans_le (K_large a)
  have rp := q.pos
  have b : ‖liftAt p z y.1-z‖ ≤ 2*(3*K₀ a*a.R j) := cap_support (by positivity) on'
  have near := close_lift (b.trans (show 2*(3*K₀ a*a.R j) ≤ nearRadius a j by
    unfold nearRadius
    linarith only [mul_nonneg k.le (Nat.cast_nonneg (α := ℝ) (a.R j))]))
  exact out (Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hy,
    Finset.mem_image_of_mem _ ((h.agree y near).mp hy)⟩)

lemma Pair.localH (h : Pair a j p z C E) (q : Data a U j p) (A : Cloud) (f : Patch) :
    (run a U).localH j p (z,C,f) A = (run a U).localH j p (z,E,f) A := by
  let G := fun B => convolve a ((run a U).U j) (a.R j) z B (up p z A)
  have e := trim_up h.symm q G
  rw [Finset.inter_comm] at e
  exact (trim_up h q G).trans e.symm

lemma Pair.cross (h : Pair a j p z C E) (q : Data a U j p) (na : Near a j p z A) :
    (run a U).crossFactor p C A = (run a U).crossFactor p E A := by
  refine congrArg (hardFactor a.η p A * ·) (Finset.prod_congr rfl fun x hx => ?_)
  have off (y : Plane × Bits) (far : ¬ Close p z (nearRadius a j) y.1) :
      step01 ((sepDist p x.1 y.1 - a.η)/a.η) = 1 :=
    Swap.step_one ((one_le_div q.valid.2.2.1).mpr (by linarith only [distant q (na x hx) far]))
  apply Finset.prod_congr_of_eq_on_inter
  · exact fun y hy out => off y fun near => out ((h.agree y near).mp hy)
  · exact fun y hy out => off y fun near => out ((h.agree y near).mpr hy)
  exact fun _ _ _ => rfl

lemma Pair.retained (h : Pair a j p z C E) (b : Collar a j p z f) :
    retained a j p (z,C,f) = retained a j p (z,E,f) := by
  ext x
  simp only [Concrete.retained,Finset.mem_filter]
  refine and_congr_left fun ⟨v,hv,_,e⟩ => h.agree x (within (close_lift ?_))
  rw [← e]
  exact b v hv

lemma Selected.roots (s : Selected a j p z C A f) :
    Near a j p z (A ∪ retained a j p (z,C,f)) := by
  intro x hx
  rcases Finset.mem_union.mp hx with ha|hr
  · exact s.near x ha
  obtain ⟨_,v,hv,_,e⟩ := Finset.mem_filter.mp hr
  rw [← e]
  exact close_lift (s.collar v hv)

private lemma bit_length (q : Data a U j p) (hk : k ≤ a.topBit j) :
    let l := (run a U).spacing (birth a k)
    0 < l ∧ 10*(2^k:ℕ)*l + 2*K₀ a*a.R j ≤ nearRadius a j := by
  have ij : birth a k ≤ j := by
    unfold birth
    split
    · exact Nat.find_min' _ hk
    exact Nat.zero_le _
  obtain ⟨lp,le⟩ := spacing_range q.valid q.spaced ij
  have pow : (2^k:ℕ) ≤ a.R j :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans (bit_count (q.one j)).2
  have lim : ((2^k:ℕ):ℝ) * (run a U).spacing (birth a k) ≤ (a.R j:ℝ)*K₀ a :=
    mul_le_mul (Nat.cast_le.mpr pow) le lp.le (Nat.cast_nonneg _)
  refine ⟨lp,?_⟩
  unfold nearRadius
  linarith only [lim,mul_nonneg (zero_le_one.trans (K_large a)) (Nat.cast_nonneg (α := ℝ) (a.R j))]

lemma Pair.bits (h : Pair a j p z C E) (q : Data a U j p) (s : Selected a j p z C A f) :
    let r := run a U
    r.bits j p (C ∪ A) (A ∪ r.retained j p (z,C,f)) =
      r.bits j p (E ∪ A) (A ∪ r.retained j p (z,E,f)) := by
  intro r
  change r.bits j p (C ∪ A) (A ∪ Concrete.retained a j p (z,C,f)) =
    r.bits j p (E ∪ A) (A ∪ Concrete.retained a j p (z,E,f))
  rw [← h.retained s.collar]
  refine Finset.prod_congr rfl fun x hx => Finset.prod_congr rfl fun k hk => ?_
  obtain ⟨pos,lim⟩ := bit_length q (k := k) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  refine End.bit_local pos q.size.τ.τ.1 q.small (S := Concrete.support p (C ∪ A))
    (T := Concrete.support p (E ∪ A)) (x := x.1) (y := x.1) ?_ x.2
  intro u hu
  have norm : ‖u+x.1-x.1‖ ≤ 10*(2^k:ℕ)*(run a U).spacing (birth a k) := by
    rwa [add_sub_cancel_right]
  exact (h.union_agree A).support_iff
    ((close_triangle (s.roots x hx) (close_zero norm)).mono lim)

lemma Pair.gamma (h : Pair a j p z C E) (q : Data a U j p) (s : Selected a j p z C A f) :
    (run a U).gamma j p (z,C,f) A = (run a U).gamma j p (z,E,f) A := by
  let r := run a U
  have c : separated p r.a.η (C ∪ A) ∧ Disjoint C A := ⟨s.ok.sep,s.dis⟩
  have e : separated p r.a.η (E ∪ A) ∧ Disjoint E A :=
    ⟨(h.add q s.near s.ok).right.sep,h.disjoint s.near s.dis⟩
  rw [Run.gamma,Run.gamma]
  rw [ite_eq_left c,ite_eq_left e,h.chem q s,h.cross q s.near,h.bits q s]

lemma Pair.refill (h : Pair a j p z C E) (q : Data a U j p) (A : Cloud) (f : Patch) :
    (run a U).refill j p (z,C,f) A = (run a U).refill j p (z,E,f) A :=
  h.weight q A f false

lemma Pair.density (h : Pair a j p z C E) (q : Data a U j p) (A : Cloud) (f : Patch) :
    let r := run a U
    r.refill j p (z,C,f) A * r.gamma j p (z,C,f) A * Real.exp (r.localH j p (z,C,f) A) =
    r.refill j p (z,E,f) A * r.gamma j p (z,E,f) A * Real.exp (r.localH j p (z,E,f) A) := by
  intro r
  rw [← h.refill q A f]
  by_cases off : (run a U).refill j p (z,C,f) A = 0
  · rw [off,zero_mul,zero_mul,zero_mul,zero_mul]
  have s := q.selected (show Concrete.weight a (run a U).spacing j p (z,C,f) A false ≠ 0 from off)
  rw [h.gamma q s,h.localH q A f]

lemma Pair.Zn (h : Pair a j p z C E) (q : Data a U j p) (f : Patch) :
    (run a U).Zn j p (z,C,f) = (run a U).Zn j p (z,E,f) :=
  congrArg (integrate (a.topBit j+1) (polygon a j p (z,C,f)))
    (funext fun A => congrArg ENNReal.ofReal (h.density q A f))

end Orient.Evo.FlowLocal
