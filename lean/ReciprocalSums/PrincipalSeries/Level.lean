import ReciprocalSums.ModularProjectors.GoodSlice
import ReciprocalSums.CMForms.CMOrder
import ReciprocalSums.Descent.FreyCurves.Mellin
import ReciprocalSums.DescentCohomology.CTWake

/-!
# Removing superfluous levels from an elliptic period law
No newform projector is used.  At an extraneous prime, the full
unramified Hecke equation and the U-operator at the larger level give
a period law for F(qz).  Integral left and right shears then recover
the entire smaller congruence group, not only a Borel intersection.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.HomeLevel
open ReciprocalSums.ModularForms.Projector UpperHalfPlane Matrix QSeries ReciprocalSums.EllipticCurves.TateImage
open scoped Classical MatrixGroups
variable {q N M d:ℕ} {F:ℍ→ℂ} {G:AddSubgroup ℂ}
    {L:PeriodPair} {α β:ℂ} {m δ:ℚ} {b:ℕ→ℤ}
    {D:ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β}

private theorem frac (γ : SL(2,ℤ)) (z : ℍ) :
    ((γ•z:ℍ):ℂ)=((γ 0 0:ℂ)*z+(γ 0 1:ℂ))/((γ 1 0:ℂ)*z+(γ 1 1:ℂ)) := by
  rw [coe_specialLinearGroup_apply γ z]
  simp

private theorem det_one (γ : SL(2,ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0=1 := by
  have h := γ.property
  rwa [Matrix.det_fin_two] at h

private def unimod (a b c d : ℤ) (h : a*d-b*c=1) : SL(2,ℤ) :=
  ⟨!![a,b;c,d],by rw [Matrix.det_fin_two];exact h⟩
def step (i:ℤ) (z:ℍ) : ℍ :=
  ⟨(z:ℂ)+i,by simpa using z.im_pos⟩

theorem step_law (h:ReciprocalSums.ModularForms.Projector.law M G F) (i:ℤ) (z:ℍ) : F (step i z)-F z∈G:=by
  let τ:=unimod 1 i 0 1 (by ring)
  have he:step i z=τ•z:=by
    apply UpperHalfPlane.ext
    rw [frac]
    change (z:ℂ)+i=(((1:ℤ):ℂ)*z+i)/(((0:ℤ):ℂ)*z+((1:ℤ):ℂ))
    simp
  rw [he]
  exact h τ (dvd_zero _) z

/-- A unimodular pair has a unit pivot in the prime field. -/
theorem pivot [Fact q.Prime] {a b c d:ℤ} (h:a*d-b*c=1) :
    ∃i j k:ℤ, b+i*d+(a+i*c)*j=(q:ℤ)*k:=by
  have hp:∃i:ℤ,((a+i*c:ℤ):ZMod q)≠0:=by
    by_cases ha:(a:ZMod q)=0
    · refine ⟨1,?_⟩
      simp only [Int.cast_add,ha,one_mul,zero_add]
      intro hc
      have he:=congrArg (fun x:ℤ=>(x:ZMod q)) h
      simp [ha,hc] at he
    exact ⟨0,by simpa using ha⟩
  obtain ⟨i,hi⟩:=hp
  let x:ZMod q:= -((b+i*d:ℤ):ZMod q)/((a+i*c:ℤ):ZMod q)
  have hx:((a+i*c:ℤ):ZMod q)*x= -((b+i*d:ℤ):ZMod q):=mul_div_cancel₀ _ hi
  have hd:(q:ℤ)∣b+i*d+(a+i*c)*(x.val:ℤ):=by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_mul,Int.cast_natCast,
      ZMod.natCast_zmod_val,hx,add_neg_cancel]
  obtain ⟨k,hk⟩:=hd
  exact ⟨i,(x.val:ℤ),k,hk⟩

theorem undo [Fact q.Prime] (ho:Odd q) (h:ReciprocalSums.ModularForms.Projector.law (q*N) G F)
    (h':ReciprocalSums.ModularForms.Projector.law (q*N) G (fun z=>F (multiple z q ho))) : ReciprocalSums.ModularForms.Projector.law N G F:=by
  intro γ hg z
  obtain ⟨i,j,k,hk⟩:=pivot (q:=q) (det_one γ)
  have hdet:(γ 0 0+i*γ 1 0)*(γ 1 1+γ 1 0*j)-k*((q:ℤ)*γ 1 0)=1:=by
    linear_combination det_one γ + (γ 1 0)*hk
  let ε:=unimod _ _ _ _ hdet
  have hn:((q*N:ℕ):ℤ)∣ε 1 0:=by
    rw [Nat.cast_mul]
    exact mul_dvd_mul (dvd_refl (q:ℤ)) hg
  let t:=shrink (Fact.out:q.Prime).pos (step (-j) z)
  have hq:(q:ℂ)≠0:=Nat.cast_ne_zero.mpr (Fact.out:q.Prime).ne_zero
  have hz:multiple t q ho=step (-j) z:=by
    apply UpperHalfPlane.ext
    exact mul_div_cancel₀ _ hq
  have hc:(γ 1 0:ℂ)*z+(γ 1 1:ℂ)≠0:=by
    intro he
    apply (γ•z:ℍ).ne_zero
    rw [frac]
    exact div_eq_zero_iff.mpr (Or.inr he)
  have hl:multiple (ε•t) q ho=step i (γ•z):=by
    apply UpperHalfPlane.ext
    change (q:ℂ)*((ε•t:ℍ):ℂ)=((γ•z:ℍ):ℂ)+(i:ℂ)
    rw [frac,frac]
    change (q:ℂ)*((((γ 0 0+i*γ 1 0:ℤ):ℂ)*(((z:ℂ)+((-j:ℤ):ℂ))/q)+k)/
      ((((q:ℤ)*γ 1 0:ℤ):ℂ)*(((z:ℂ)+((-j:ℤ):ℂ))/q)+((γ 1 1+γ 1 0*j:ℤ):ℂ)))=_
    push_cast
    rw [show (q:ℂ)*γ 1 0*(((z:ℂ)+ -(j:ℂ))/q)+(γ 1 1+(γ 1 0:ℂ)*j)=
        (γ 1 0:ℂ)*z+γ 1 1 by field_simp;ring]
    have hk':=((congrArg (fun u:ℤ=>(u:ℂ)) hk))
    push_cast at hk'
    rw [←mul_div_assoc,div_eq_iff hc,add_mul _ (i:ℂ) _,div_mul_cancel₀ _ hc,
      show ((γ 0 0:ℂ)+i*γ 1 0)*(((z:ℂ)+ -(j:ℂ))/q)=
        (((γ 0 0:ℂ)+i*γ 1 0)*((z:ℂ)+ -(j:ℂ)))/q by ring,
      mul_add (q:ℂ) _ (k:ℂ),mul_div_cancel₀ _ hq]
    linear_combination -hk'
  have h₀:=h' ε hn t
  change F (multiple (ε•t) q ho)-F (multiple t q ho)∈G at h₀
  rw [hl,hz] at h₀
  have he:=G.add_mem (G.sub_mem h₀ (step_law h i (γ•z))) (step_law h (-j) z)
  convert he using 1
  abel

open Return.Landing in
def line (m:ℚ) (d:ℕ) (b:ℕ→ℤ) (c:ℂ) (z:ℍ) := ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.arg m d b c z

theorem intact [Fact q.Prime] (ho:Odd q) (hb:Allow d b)
    (hx:¬q∣d) (m:ℚ) (c:ℂ) (z:ℍ) :
    line m d b c (multiple z q ho)=pointTrace m q • line m d b c z -
      U (Fact.out:q.Prime).pos (line m d b c) z:=by
  have hp:=hecke_image (AddMonoidHom.id ℂ) c m hb hx z
  rw [Fintype.sum_option] at hp
  apply eq_sub_of_add_eq
  unfold ReciprocalSums.ModularForms.Projector.U ReciprocalSums.ModularForms.Projector.packet line ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.arg
  rw [show (∑i:Fin q,c*eichler m d b (shift i (shrink (Fact.out:q.Prime).pos z)))=
      ∑i:Fin q,c*eichler m d b (QSeries.branch q z (some i)) by
      refine Finset.sum_congr rfl (fun i _=>?_ )
      change c*eichler m d b ((z:ℂ)/q+(i.val:ℂ)/q) = c*eichler m d b (((z:ℂ)+i.val)/q)
      rw [add_div]]
  exact hp

theorem lower [Fact q.Prime] (ho:Odd q) (hb:Allow d b)
    (hx:¬q∣d) {c:ℂ} (h:ReciprocalSums.ModularForms.Projector.law (q*N) G (line m d b c)) :
    ReciprocalSums.ModularForms.Projector.law N G (line m d b c) := by
  apply undo ho h
  have hU:=ReciprocalSums.ModularForms.Projector.law.slice h (Fact.out:q.Prime).pos (dvd_mul_right q N) (dvd_refl _)
  intro γ hg z
  change line m d b c (multiple (γ•z) q ho)-line m d b c (multiple z q ho)∈G
  rw [intact ho hb hx,intact ho hb hx,sub_sub_sub_comm,←smul_sub]
  exact G.sub_mem (G.zsmul_mem (h γ hg z) _) (hU γ hg z)

def same (d N:ℕ) := ∀p:ℕ,p.Prime→(p∣N ↔ p∣d)

theorem remove_good (hM:0<M) (hd₀:0<d) (hd:2∣d) (hb:Allow d b)
    {c:ℂ} (h:ReciprocalSums.ModularForms.Projector.law M G (line m d b c)) :
    ∃N:ℕ, d∣N ∧ 0<N ∧ same d N ∧ ReciprocalSums.ModularForms.Projector.law N G (line m d b c) := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hp:∀q:ℕ,q.Prime→q∣M→q∣d
    · refine ⟨M*d,dvd_mul_left _ _,mul_pos hM hd₀,?_,?_⟩
      · intro q hq
        exact ⟨fun hx=>(hq.dvd_mul.mp hx).elim (hp q hq) id,fun hx=>dvd_mul_of_dvd_right hx _⟩
      · intro γ hg z
        apply h γ _ z
        rw [Nat.cast_mul] at hg
        exact (dvd_mul_right (M:ℤ) (d:ℤ)).trans hg
    push Not at hp
    obtain ⟨q,hq,hqm,hqd⟩:=hp
    have ho:=hq.odd_of_ne_two (by intro h';rw [h'] at hqd;exact hqd hd)
    let : Fact q.Prime:=⟨hq⟩
    obtain ⟨k,hk⟩:=hqm
    have hk':0<k:=Nat.pos_of_ne_zero (by intro h₀;rw [hk,h₀,mul_zero] at hM;omega)
    have hlt:k<M:=by rw [hk];exact lt_mul_of_one_lt_left hk' hq.one_lt
    rw [hk] at h
    exact ih k hlt hk' (lower ho hb hqd h)


/-- A larger level with the same prime radical has identical Euler
coefficients, including repeated prime powers. -/
theorem same.series (h:same d N) (m:ℚ) (b:ℕ→ℤ) :
    eichlerDisk m N b=eichlerDisk m d b:=by
  funext t
  apply tsum_congr
  intro n
  have ha:a m N b n=a m d b n:=by
    by_cases hn:n=0
    · simp [hn,a_zero]
    simp only [a,ite_eq_right hn]
    refine Finset.prod_congr rfl fun p hp=>?_
    simp only [QSeries.factor,h p (Nat.mem_primeFactors.mp hp).1]
  simp only [coeff,ha]

theorem same.tame (h:same d N) (hd:0<d) (hn:0<N) : CM.tame N=CM.tame d:=by
  unfold CM.tame
  congr 1
  ext p
  simp only [Nat.mem_primeFactors]
  by_cases hp:p.Prime
  · simp [hp,h p hp,hn.ne',hd.ne']
  simp [hp]

open Return.Landing
/-- No upper bound on the level, no condition at even indices, no
normalization of the constant term, and no growth assumption. -/
theorem odd_read {f:ℕ→ℂ} {c:ℂ} (hf:series f F)
    (ho:∀n:ℕ,Odd n→f n=c*coeff m d b n)
    (hd:2∣d) (hb:Allow d b) (z:ℍ) :
    F z-F (halfTurn z)=line m d (trim b [2]) (2*c) z:=by
  have ht:=absolutely m (allow_trim hb [2]) (qt_small z.im_pos)
  refine ((hf z).sub (hf (halfTurn z))).unique ?_
  refine (ht.hasSum.mul_left (2*c)).congr_fun ?_
  intro n
  rw [qt_halfTurn]
  rcases Nat.even_or_odd n with h|h
  · rw [h.neg_pow,sub_self]
    obtain ⟨i,rfl⟩:=even_iff_two_dvd.mp h
    simp [coeff,a_bad hd,trim]
  have he:coeff m d (trim b [2]) n=coeff m d b n:=by
    unfold coeff
    rw [a_congr m (trim b [2]) b d n]
    intro p hp _
    have hn:p≠2:=by
      intro he
      subst p
      exact Nat.not_even_iff_odd.mpr h (even_iff_two_dvd.mpr (Nat.mem_primeFactors.mp hp).2.1)
    simp [trim,hn]
  rw [h.neg_pow,he,ho n h]
  ring

theorem odd_level {f:ℕ→ℂ} {c:ℂ} (hf:series f F)
    (ho:∀n:ℕ,Odd n→f n=c*coeff m d b n)
    (hd:2∣d) (hb:Allow d b) (h:ReciprocalSums.ModularForms.Projector.law M G F) :
    ReciprocalSums.ModularForms.Projector.law ((2*M)^2) G (line m d (trim b [2]) (2*c)):=by
  intro γ hg z
  have hM:(M:ℤ)∣(((2*M)^2:ℕ):ℤ):=by
    have hl:M∣(2*M)^2:=dvd_pow (dvd_mul_left M 2) (by decide:2≠0)
    exact_mod_cast hl
  obtain ⟨θ,hθ,ht⟩:=half_lift (dvd_mul_right 2 M) hg
  rw [←odd_read hf ho hd hb,←odd_read hf ho hd hb,sub_sub_sub_comm,←ht]
  exact G.sub_mem (h γ (hM.trans hg) z) (h θ (hM.trans hθ) (halfTurn z))

theorem descend {f:ℕ→ℂ} (hf:series f F)
    (ho:∀n:ℕ,Odd n→f n=((δ:ℂ)/D.r)*coeff m d b n)
    (hd₀:0<d) (hd:2∣d) (hb:Allow d b) (hM:0<M) (h:ReciprocalSums.ModularForms.Projector.law M L.lattice.toAddSubgroup F) :
    ∃N:ℕ,d∣N ∧ 0<N ∧ same d N ∧
      Modular (m:=m) D N (trim b [2]) (2*δ) := by
  obtain ⟨N,hN,hp,hs,hl⟩:=remove_good (by positivity : 0<(2*M)^2)
    hd₀ hd (allow_trim hb [2]) (odd_level hf ho hd hb h)
  refine ⟨N,hN,hp,hs,?_⟩
  have he:((2*δ:ℚ):ℂ)/D.r=2*((δ:ℂ)/D.r):=by push_cast;ring
  intro γ hg z
  have hl₀:=hl γ hg z
  simp only [line,Return.Landing.arg,eichler,he,hs.series] at hl₀ ⊢
  exact hl₀

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.HomeLevel
end


/-!
# A period criterion for the integral Frey equation
Any congruence level suffices. No restriction at even indices, including
zero, and no condition at multiples of either twisting prime. Only the
product of the two actual quadratic characters is used. The period
lattice belongs to the original integral equation, not to its complex
Legendre change of variables.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open UpperHalfPlane WeierstrassCurve ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.Diophantine.Parity
open ReciprocalSums.EllipticCurves.Center.Receiver.CM CM.Velu CM.Return.Landing CM.QSeries
open ReciprocalSums.ModularForms.Projector ZMod
open AxisPair.HomeLevel ReciprocalSums.WeilPairing.FixedOdd
open scoped Classical MatrixGroups

variable {k N p q d X Y T U V : ℕ} {m ε δ : ℚ} {L : PeriodPair} {α β : ℂ}

/-- The supplied period law must have the true odd Euler coefficients.
The `[2]` term only suppresses even indices. -/
def Narrow (D:Mark L α β) (m:ℚ) : Prop :=
  ∃(d:ℕ) (b:ℕ→ℤ) (δ:ℚ), 1<d ∧ 2∣d ∧ supports m d ∧ Allow d b ∧
    (∀q∈tame d,∀[Fact q.Prime],q∣ReciprocalSums.DescentCohomology.Geometry.bad m ∧ b q=badTrace m q) ∧ δ≠0 ∧ AxisPair.Modular (m:=m) D d (trim b [2]) δ

def residue (m:ℚ) (p:ℕ) : ℤ := if h:p.Prime then @badTrace m p ⟨h⟩ else 0

lemma residue_true (m:ℚ) (p:ℕ) [hp:Fact p.Prime] :
    residue m p=badTrace m p:=by rw [residue,dite_eq_left hp.out]

lemma residue_allow (m:ℚ) (N:ℕ) : Allow N (residue m):=by
  intro p hp _
  let : Fact p.Prime:=⟨hp⟩
  have ht:1≤(p:ℤ)^2:=one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  rw [residue_true,badTrace]
  split
  · rcases Int.units_eq_one_or (Node.localSign (-scaleAt m p)) with h|h <;> simpa [h] using ht
  · simp

lemma residue_real (s:Sample k ε m) :
    ∀q∈tame (QSeries.bad m),∀[Fact q.Prime],q∣ReciprocalSums.DescentCohomology.Geometry.bad m ∧ residue m q=badTrace m q:=by
  have hd := bad_twice s
  intro q hq hf
  rw [hd,tame] at hq
  obtain ⟨hne,hq'⟩:=Finset.mem_erase.mp hq
  have hv:¬q∣2:=fun ha=>hne ((Nat.prime_dvd_prime_iff_eq hf.out Nat.prime_two).mp ha)
  exact ⟨(hf.out.dvd_mul.mp (Nat.mem_primeFactors.mp hq').2.1).resolve_left hv,residue_true m q⟩

theorem from_odd (s:Sample k ε m) (D:Mark L α β) {F:ℍ→ℂ} {f:ℕ→ℂ}
    (hM:0<N) (hd:δ≠0) (h:ReciprocalSums.ModularForms.Projector.law N L.lattice.toAddSubgroup F) (hs:series f F)
    (ho:∀n:ℕ,Odd n→f n=((δ:ℂ)/D.r)*coeff m (QSeries.bad m) (residue m) n) :
    Narrow D m:=by
  have hbd:0<QSeries.bad m:=QSeries.bad_pos s.gates.1.ne' s.gates.2.1.ne
  have h2:2∣QSeries.bad m:=by
    rw [QSeries.bad]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  obtain ⟨R,dvd,hR,he,hmod⟩:=CM.AxisPair.HomeLevel.descend (D:=D) hs ho hbd h2 (residue_allow _ _) hM h
  have hr:2∣R:=h2.trans dvd
  refine ⟨R,residue m,2*δ,(show 1<R from Nat.le_of_dvd hR hr),hr,fun p _ hp=>hp.trans dvd,
    residue_allow _ _,?_,mul_ne_zero (by norm_num) hd,hmod⟩
  rw [he.tame hbd hR]
  exact residue_real s

lemma pole_zero (fr:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m) [hp:Fact p.Prime] (hv:p=U ∨ p=V) :
    residue m p=0 ∧ p∣QSeries.bad m:=by
  have hpoles:p∣U*V:=by rcases hv with h|h <;> rw [h] <;> simp
  obtain ⟨hb,ht⟩:=pole_cost fr hpoles
  rw [residue_true,ht,QSeries.bad,(frame_fraction fr).2]
  exact ⟨rfl,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpoles 2) _) _⟩

lemma pole_read (fr:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m) [Fact p.Prime] (hv:p=U ∨ p=V)
    {n:ℕ} (hn:p∣n) :
    coeff m (QSeries.bad m) (residue m) n=0 ∧ (quadraticChar (ZMod p) n:ℂ)=0:=by
  obtain ⟨hb,hd⟩:=pole_zero fr hv
  refine ⟨?_,?_⟩
  · obtain ⟨u,rfl⟩:=hn
    rw [coeff,a_bad hd,hb,zero_mul,Int.cast_zero,zero_div]
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hn,MulChar.map_zero,Int.cast_zero]

def OddPrimitive (W:WeierstrassCurve ℤ) (m:ℚ) (U V:ℕ) [Fact U.Prime] [Fact V.Prime] : Prop :=
  ∃(P:PeriodPair) (_:Actual W P) (M:ℕ) (F:ℍ→ℂ) (f:ℕ→ℂ) (δ:ℚ),
    0<M ∧ δ≠0 ∧ ReciprocalSums.ModularForms.Projector.law M P.lattice.toAddSubgroup F ∧ series f F ∧
    ∀n:ℕ,Odd n→¬U∣n→¬V∣n→
      (quadraticChar (ZMod U) n:ℂ)*(quadraticChar (ZMod V) n:ℂ)*f n=
        (δ:ℂ)*coeff m (QSeries.bad m) (residue m) n

theorem integral_descent (s:Sample k ε m)
    (fr:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m) (D:Mark L α β) (he:WP.lam L α β=(m:ℂ))
    (h:@OddPrimitive (curve d X Y U V) m U V ⟨fr.up⟩ ⟨fr.vp⟩) :
    Narrow D m:=by
  let : Fact U.Prime:=⟨fr.up⟩
  let : Fact V.Prime:=⟨fr.vp⟩
  have hg:=joint (U:=U) (V:=V) fr.uodd fr.vodd
  have hn:tau U*tau V≠0:=by
    intro hz
    exact nonzero fr (by rw [←hg,hz,zero_pow (by decide:2≠0)])
  obtain ⟨P,hP,M,F,f,δ,hM,hδ,hl,hs,hf⟩:=h
  obtain ⟨Q,hQ,hℓ⟩:=for_target fr D he hg hn
  rw [intrinsic hP hQ] at hl
  let c:=tau U*tau V/(2*D.r)
  have h₀:ReciprocalSums.ModularForms.Projector.law M L.lattice.toAddSubgroup (fun z=>c*F z):=by
    intro γ hc z
    obtain ⟨u,hu,he⟩:=(hℓ _).mp (hl γ hc z)
    rw [←mul_sub,he]
    have hc : c*(2*D.r/(tau U*tau V)) = 1 := by
      unfold c
      rw [div_mul_div_comm, mul_comm (2*D.r), div_self (mul_ne_zero hn (mul_ne_zero (by norm_num) D.rne))]
    rw [←mul_assoc,hc,one_mul]
    exact hu
  have h₁:series (fun n=>c*f n) (fun z=>c*F z):=by
    intro z
    exact ((hs z).mul_left c).congr_fun (fun n => mul_assoc _ _ _)
  have hB:(B U V:ℚ)≠0:=Int.cast_ne_zero.mpr (Int.cast_ne_zero.mp (nonzero fr))
  have hM':0<M*V^2*U^2:=mul_pos (mul_pos hM (pow_pos fr.vp.pos _)) (pow_pos fr.up.pos _)
  apply from_odd s D hM' (mul_ne_zero (div_ne_zero hB (by norm_num: (2:ℚ)≠0)) hδ)
    (twist_law U (twist_law V h₀)) (twist_series fr.uodd (twist_series fr.vodd h₁))
  intro n hodd
  have hcover:(quadraticChar (ZMod U) n:ℂ)*(quadraticChar (ZMod V) n:ℂ)*f n=
      (δ:ℂ)*coeff m (QSeries.bad m) (residue m) n:=by
    by_cases hU:U∣n
    · obtain ⟨hh,hx⟩:=pole_read fr (Or.inl rfl) hU
      rw [hh,hx,zero_mul,zero_mul,mul_zero]
    by_cases hV:V∣n
    · obtain ⟨hh,hx⟩:=pole_read fr (Or.inr rfl) hV
      rw [hh,hx,mul_zero,zero_mul,mul_zero]
    exact hf n hodd hU hV
  unfold c
  push_cast
  rw [←hg]
  calc
    _ = ((tau U*tau V)^2/(2*D.r))*((quadraticChar (ZMod U) n:ℂ)*
          (quadraticChar (ZMod V) n:ℂ)*f n):=by ring
    _ = _:=by rw [hcover];ring

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey
end


/-!
# A primitive for the semistable integral equation alone suffices
Use the usual degree-one Euler recurrence at primes of bad reduction of
the integral equation, and the degree-two recurrence otherwise.  There
are no coefficients of the Legendre curve in the input predicate.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open WeierstrassCurve ReciprocalSums.EllipticCurves.TateImage Finset ZMod CM.QSeries ReciprocalSums.WeilPairing.FixedOdd
open UpperHalfPlane ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ModularForms.Projector CM.Return.Landing
open scoped Classical

variable {d X Y T U V q k:ℕ} {m ε:ℚ}

def goodTerm (r:ℤ) (q:ℕ) : ℕ→ℤ
  | 0 => 1
  | 1 => r
  | n+2 => r*goodTerm r q (n+1) - q*goodTerm r q n

def eulerAt (W:WeierstrassCurve ℤ) (q j:ℕ) : ℤ :=
  if hf:q.Prime then
    let : Fact q.Prime := ⟨hf⟩
    if (q:ℤ)∣W.Δ then raw W q ^ j else goodTerm (raw W q) q j
  else 0

def euler (W:WeierstrassCurve ℤ) (n:ℕ) : ℤ :=
  if n=0 then 0 else ∏ p∈n.primeFactors,eulerAt W p (n.factorization p)

def Primitive (W:WeierstrassCurve ℤ) (U V:ℕ) : Prop :=
  ∃(P:PeriodPair) (_:Actual W P) (M:ℕ) (F:ℍ→ℂ) (f:ℕ→ℂ) (δ:ℚ),
    0<M ∧ δ≠0 ∧ ReciprocalSums.ModularForms.Projector.law M P.lattice.toAddSubgroup F ∧ series f F ∧
    ∀n:ℕ,Odd n→¬U∣n→¬V∣n→f n=(δ:ℂ)*euler W n/n

lemma goodTerm_twist (r a:ℤ) (h:a^2=1) (q:ℕ) (j:ℕ) :
    a^j*goodTerm r q j=goodTerm (a*r) q j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [goodTerm]
  | one => simp [goodTerm]
  | more n h₀ h₁ =>
    change a^(n+2) * (r * goodTerm r q (n+1) - q * goodTerm r q n) =
      a*r * goodTerm (a*r) q (n+1) - q * goodTerm (a*r) q n
    rw [←h₀,←h₁,mul_sub]
    congr 1
    · rw [pow_succ];ring
    · rw [pow_add,h];ring

lemma goodTerm_trace (m:ℚ) (q:ℕ) [hf:Fact q.Prime] (j:ℕ) :
    goodTerm (pointTrace m q) q j=localCoeff m q j := by
  induction j using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [goodTerm,localCoeff,aprime,hf.out]
  | more n h₀ h₁ => rw [goodTerm,localCoeff,h₀,h₁,aprime,dite_eq_left hf.out]

lemma local_twist (fr:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m) [hf:Fact q.Prime]
    (ho:q≠2) (hp:¬q∣U*V) (j:ℕ) :
    quadraticChar (ZMod q) (B U V:ZMod q)^j * eulerAt (curve d X Y U V) q j=
      factor m (bad m) (residue m) q j := by
  have ht:=raw_at fr ho hp
  simp only [eulerAt,dite_eq_left hf.out]
  simp only [frame_bad fr ho hp,factor,residue_true]
  by_cases h:q∣bad m
  · rw [ite_eq_left h,ite_eq_left h,←mul_pow,ht,ite_eq_left h]
  rw [ite_eq_right h,ite_eq_right h,goodTerm_twist _ _ (quadraticChar_sq_one (residue_rewrite fr hp).2.1),
    ht,ite_eq_right h,goodTerm_trace]

private lemma chi_prod (p:ℕ) [Fact p.Prime] {n:ℕ} (hn:n≠0) :
    quadraticChar (ZMod p) n=
      ∏ q∈n.primeFactors, quadraticChar (ZMod p) q ^ n.factorization q := by
  have hx : (∏ q∈n.primeFactors,q^n.factorization q)=n :=
    (Nat.prod_factorization_eq_prod_primeFactors (n:=n) (fun q j=>q^j)).symm.trans
      (Nat.prod_factorization_pow_eq_self hn)
  conv_lhs => rw [←hx,Nat.cast_prod,map_prod]
  simp only [Nat.cast_pow,map_pow]

lemma global_twist (fr:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m) [Fact U.Prime] [Fact V.Prime]
    {n:ℕ} (hn:Odd n) (hu:¬U∣n) (hv:¬V∣n) :
    quadraticChar (ZMod U) n * quadraticChar (ZMod V) n * euler (curve d X Y U V) n =
      CM.QSeries.a m (bad m) (residue m) n := by
  have hn0:n≠0:=by obtain ⟨k,hk⟩:=hn;omega
  rw [euler,ite_eq_right hn0,CM.QSeries.a,ite_eq_right hn0,
      chi_prod U hn0,chi_prod V hn0,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro q hq
  obtain ⟨hf,hdiv,_⟩:=Nat.mem_primeFactors.mp hq
  let : Fact q.Prime:=⟨hf⟩
  have hodd:q≠2:=by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hdiv)
  have hq':¬q∣U*V:=by
    intro h
    rcases hf.dvd_mul.mp h with h|h
    · exact hu (((Nat.prime_dvd_prime_iff_eq hf fr.up).mp h) ▸ hdiv)
    · exact hv (((Nat.prime_dvd_prime_iff_eq hf fr.vp).mp h) ▸ hdiv)
  rw [←mul_pow,←character_B hodd fr.uodd fr.vodd,local_twist fr hodd hq']

theorem Primitive.twisted (fr:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m) (h:Primitive (curve d X Y U V) U V) :
    @OddPrimitive (curve d X Y U V) m U V ⟨fr.up⟩ ⟨fr.vp⟩ := by
  let : Fact U.Prime:=⟨fr.up⟩
  let : Fact V.Prime:=⟨fr.vp⟩
  obtain ⟨P,hP,M,F,f,δ,hM,hδ,hl,hs,hf⟩:=h
  refine ⟨P,hP,M,F,f,δ,hM,hδ,hl,hs,?_⟩
  intro n hn hu hv
  rw [hf n hn hu hv,coeff,←global_twist fr hn hu hv]
  push_cast
  ring

theorem Primitive.descent (s:Sample k ε m) (fr:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m)
    {L:PeriodPair} {α β:ℂ} (D:Mark L α β) (he:WP.lam L α β=(m:ℂ))
    (h:Primitive (curve d X Y U V) U V) :
    Narrow D m := integral_descent s fr D he (h.twisted fr)

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open ReciprocalSums.EllipticCurves.Center.Receiver.Frey
