import ReciprocalSums.PrincipalSeries.Level
import ReciprocalSums.CurveModels.Sheet

/-!
# Algebraicity of the original x-coordinate detects the actual periods

The argument is over the actual lattice, not an arbitrary lattice isogenous
to it. The unique pole class is included. Uniformity in every element of
Gamma0 follows by pigeonhole on one fixed, nonspecial fibre.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom
open UpperHalfPlane PeriodPair Polynomial ReciprocalSums.ModularForms ReciprocalSums.ModularForms.Projector
open scoped Classical MatrixGroups

variable {M:ℕ} {F:ℍ→ℂ} {P:PeriodPair}

def AdditiveLaw (M:ℕ) (F:ℍ→ℂ) : Prop :=
  ∀ γ:SL(2,ℤ), (M:ℤ)∣γ 1 0 → ∃ t:ℂ, ∀ z:ℍ, F (γ • z) = F z + t

/-- No assertion is required at a pole. One equation with arbitrary
complex coefficients suffices; no rational model of the map is input. -/
def AlgebraicX (P:PeriodPair) (F:ℍ→ℂ) : Prop :=
  ∃ Q:Polynomial (Polynomial ℂ), Q≠0 ∧ ∀ z:ℍ, F z∉P.lattice →
    (Q.map (evalRingHom (jv z))).eval (℘[P] (F z))=0

def addr (P:PeriodPair) (w:ℂ) : Option (ℂ × ℂ) :=
  if w∈P.lattice then none else some (℘[P] w,℘'[P] w)

lemma addr_eq {x y:ℂ} (h:addr P x=addr P y) : x-y∈P.lattice := by
  by_cases hx:x∈P.lattice
  · by_cases hy:y∈P.lattice
    · exact P.lattice.sub_mem hx hy
    simp [addr,hx,hy] at h
  by_cases hy:y∈P.lattice
  · simp [addr,hx,hy] at h
  simp [addr,hx,hy] at h
  exact WP.eq_mod P hx hy h.1 h.2

def twistEq (P:PeriodPair) (x:ℂ) : Polynomial ℂ :=
  X^2-C (4*x^3-P.g₂*x-P.g₃)

def choices (P:PeriodPair) (R:Polynomial ℂ) : Finset (Option (ℂ × ℂ)) :=
  insert none (R.roots.toFinset.biUnion fun x =>
    (twistEq P x).roots.toFinset.image (fun y=>some (x,y)))

lemma in_choices {R:Polynomial ℂ} {w:ℂ} (hR:R≠0)
    (h:w∉P.lattice→R.eval (℘[P] w)=0) : addr P w∈choices P R := by
  by_cases hw:w∈P.lattice
  · simp [addr,hw,choices]
  have hm:(twistEq P (℘[P] w)).Monic:=monic_X_pow_sub_C _ (by decide:2≠0)
  have hy:IsRoot (twistEq P (℘[P] w)) (℘'[P] w):=by
    simp [IsRoot,twistEq,P.derivWeierstrassP_sq w hw]
  unfold choices
  rw [addr,ite_eq_right hw]
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨℘[P] w,Multiset.mem_toFinset.mpr ((mem_roots hR).mpr (h hw)),
      Finset.mem_image.mpr ⟨℘'[P] w,Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr hy),rfl⟩⟩)

lemma AlgebraicX.fibre (h:AlgebraicX P F) :
    ∃ (z:ℍ) (S:Finset (Option (ℂ × ℂ))),∀ γ:SL(2,ℤ),addr P (F (γ • z))∈S := by
  obtain ⟨Q,hQ,he⟩:=h
  have hn:∃i:ℕ,Q.coeff i≠0:=by
    by_contra! h
    apply hQ
    ext i
    simp [h]
  obtain ⟨i,hi⟩:=hn
  obtain ⟨z,hz⟩:=(jv_nonzero hi).exists
  let R:=Q.map (evalRingHom (jv z))
  have hR:R≠0:=by
    intro hr
    have hf:R.coeff i≠0:=by unfold R;rw [coeff_map];exact hz
    exact hf (by rw [hr,coeff_zero])
  refine ⟨z,choices P R,fun γ=>in_choices hR ?_⟩
  intro hp
  simpa only [R,jv_fixed γ z] using he (γ • z) hp

lemma repeats {S:Finset (Option (ℂ × ℂ))} {u t:ℂ}
    (h:∀i:ℕ,addr P (u+i • t)∈S) : S.card.factorial • t∈P.lattice := by
  obtain ⟨i,hi,j,hj,hij,hEq⟩:=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s:=Finset.range (S.card+1)) (t:=S)
      (f:=fun i:ℕ=>addr P (u+i • t)) (by simp) (fun i _=>h i)
  have hp:=addr_eq hEq
  have hm:∀a b:ℕ,a<b→b≤S.card→(u+b • t)-(u+a • t)∈P.lattice→
      S.card.factorial • t∈P.lattice:=by
    intro a b hab hb hv
    have hv':(b-a) • t∈P.lattice:=by
      rw [nsmul_eq_mul,Nat.cast_sub hab.le,sub_mul]
      simpa only [add_sub_add_left_eq_sub,nsmul_eq_mul] using hv
    obtain ⟨k,hk⟩:=Nat.dvd_factorial (Nat.sub_pos_of_lt hab) ((Nat.sub_le b a).trans hb)
    rw [hk,mul_comm,mul_smul]
    exact P.lattice.toAddSubgroup.nsmul_mem hv' k
  rw [Finset.mem_range] at hi hj
  rcases hij.lt_or_gt with hlt|hgt
  · exact hm i j hlt (by omega) (by simpa using P.lattice.neg_mem hp)
  exact hm j i hgt (by omega) hp

/-- A single positive integer works on the actual lattice for *all*
elements. This also works when the fibre has a pole or ramification. -/
theorem AlgebraicX.integral (h:AlgebraicX P F) (hF:AdditiveLaw M F) :
    ∃ c:ℕ,0<c ∧ ReciprocalSums.ModularForms.Projector.law M P.lattice.toAddSubgroup (fun z=>(c:ℂ)*F z) := by
  obtain ⟨z,S,hS⟩:=h.fibre
  refine ⟨S.card.factorial,Nat.factorial_pos _,?_⟩
  intro γ hγ w
  obtain ⟨t,ht⟩:=hF γ hγ
  have hpow (i:ℕ) : F ((γ^i) • z) = F z + i • t := by
    induction i with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_smul,ht,ih,succ_nsmul,add_assoc]
  have hm:S.card.factorial • t∈P.lattice:=repeats
    (u:=F z) (fun i=>by rw [←hpow i];exact hS (γ^i))
  change (S.card.factorial:ℂ)*F (γ • w) - (S.card.factorial:ℂ)*F w ∈ P.lattice
  rw [ht,←mul_sub,add_sub_cancel_left]
  simpa only [nsmul_eq_mul] using hm

open WeierstrassCurve ReciprocalSums.ComplexMultiplication.Analytic

theorem weaken {W:WeierstrassCurve ℤ} (hP:Actual W P) (hM:1<M) (h:AdditiveLaw M F)
    (ha:AlgebraicX P F) (hf:F∈mild) {b:ℕ→ℚ} (hb:b 0=0)
    (hs:series (fun n=>(b n:ℂ)) F) (hne:∃z w,F z≠F w) : Weak W := by
  obtain ⟨c,hc,hl⟩:=ha.integral h
  obtain ⟨z,w,hzw⟩:=hne
  refine ⟨P,hP,M,hM,_,fun n=>(c:ℚ)*b n,mild_scale hf c,by simp [hb],
    fun u=>((hs u).mul_left (c:ℂ)).congr_fun ?_,hl,z,w,?_⟩
  · intro n
    simp [mul_assoc]
  exact fun he=>hzw (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hc.ne':(c:ℂ)≠0) he)

theorem recover {W:WeierstrassCurve ℤ} (hP:Actual W P) (hM:0<M) (h:AdditiveLaw M F)
    (ha:AlgebraicX P F) {f:ℕ→ℂ} (hs:series f F)
    {U V:ℕ} (ht:∀n:ℕ,Odd n→¬U∣n→¬V∣n→f n=(euler W n:ℂ)/n) :
    Primitive W U V := by
  obtain ⟨c,hc,hl⟩:=ha.integral h
  refine ⟨P,hP,M,_,fun n=>(c:ℂ)*f n,c,hM,Nat.cast_ne_zero.mpr hc.ne',hl,
    fun z=>((hs z).mul_left (c:ℂ)).congr_fun (fun _=>mul_assoc _ _ _),?_⟩
  intro n ho hu hv
  simp only [ht n ho hu hv,Rat.cast_natCast,mul_div_assoc]

theorem descent {k d X Y T U V:ℕ} {ε m:ℚ} (s:Sample k ε m)
    (fr:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m)
    {L:PeriodPair} {α β:ℂ} (D:Mark L α β) (he:WP.lam L α β=(m:ℂ))
    (hP:Actual (curve d X Y U V) P) (hM:0<M) (h:AdditiveLaw M F)
    (ha:AlgebraicX P F) {f:ℕ→ℂ} (hs:series f F)
    (ht:∀n:ℕ,Odd n→¬U∣n→¬V∣n→f n=(euler (curve d X Y U V) n:ℂ)/n) :
    Narrow D m :=
  (recover hP hM h ha hs ht).descent s fr D he

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom
end
