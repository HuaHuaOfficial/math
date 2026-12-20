import ReciprocalSums.Descent.SplitPrimes.Warm
import ReciprocalSums.DescentCohomology.CTStage

/-! Transport to the *same* geometric board used in the finite arithmetic
test. This does not impose either of the additional strict restrictions. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Clocks
open ReciprocalSums.DescentCohomology.Artin ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative Filter
open WeierstrassCurve ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open scoped Classical ReciprocalSums.EllipticCurves.Center.System Topology

variable {m:ℚ} {a b n h:ℕ} {χ:Quad ℚ}
    {B J:Type} [AddCommGroup B] [Fintype B] [Fintype J]
    {u:cutGroup χ→*Multiplicative B} {c:J→B} {X:J→Geom m} {Y:Geom m}
    {K:IntermediateField ℚ AA} {ιc:AA ≃ₐ[K] Ω K}
    {hm:m≠0} {hl:m≠1}

def rehome (ιc:AA ≃ₐ[K] Ω K) (m:ℚ) :
    ReciprocalSums.SelmerCompanions.Geom m (-1)→+ReciprocalSums.SelmerCompanions.Geom (m:K) (-1) :=
  ReciprocalSums.SelmerCompanions.pointHom ιc.toRingHom (by simp) (by simp)

theorem rehome_act {ρ:Γ K→*K.fixingSubgroup}
    (he:Intertwines ιc ρ) (σ:Γ K) (P:ReciprocalSums.SelmerCompanions.Geom m (-1)) :
    rehome ιc m (ReciprocalSums.SelmerCompanions.act m (-1) (ρ σ).val P)=
      ReciprocalSums.SelmerCompanions.act (m:K) (-1) σ (rehome ιc m P) := by
  have h₁ : ιc.toRingHom (ι ℚ m)=ι K (m:K) :=by simp
  have h₂ : ιc.toRingHom (ι ℚ (-1))=ι K (-1) :=by simp
  change ReciprocalSums.SelmerCompanions.onPoints ιc.toRingHom h₁ h₂ (ReciprocalSums.SelmerCompanions.act _ _ _ P)=
    ReciprocalSums.SelmerCompanions.act _ _ _ (ReciprocalSums.SelmerCompanions.onPoints ιc.toRingHom h₁ h₂ P)
  cases P with
  | zero=>rfl
  | some x y h=>
    rw [ReciprocalSums.SelmerCompanions.act_some,ReciprocalSums.SelmerCompanions.onPoints_some,ReciprocalSums.SelmerCompanions.onPoints_some,ReciprocalSums.SelmerCompanions.act_some,
        Affine.Point.some.injEq]
    exact ⟨he σ x,he σ y⟩

variable {ρ:Γ K→*K.fixingSubgroup} {g:Γ K→*cutGroup χ}

def stated (E:Integral.Entry hm hl u c X Y) (q:B→+Grid h)
    (ιc:AA ≃ₐ[K] Ω K) (g:Γ K→*cutGroup χ) (a b n:ℕ) (σ:Γ K) :
    Board (m:K) (-1) :=
  fun i j=>rehome ιc m (view i j (extract E q a b n (g σ)))

theorem stated_slide (E:Integral.Entry hm hl u c X Y) (q:B→+Grid h)
    (ιc:AA ≃ₐ[K] Ω K) (g:Γ K→*cutGroup χ) (a b n d t v:ℕ) (σ:Γ K) (i j:ℕ) :
    (2:ℕ)^d • stated E q ιc g (a+d) (b+t) (n+v) σ (i+t) (j+v) =
      stated E q ιc g a b n σ i j := by
  unfold stated
  rw [←map_nsmul,Clocks.slide]

theorem wave_at (he:Intertwines ιc ρ) (hρ:∀σ,(g σ).val=(ρ σ).val)
    (s v:Γ K→ℕ) (σ:Γ K) (y:Carrier m a b n)
    (t:Grid h) (hs:t.1.val=s σ) (hv:t.2.val=v σ) :
    (fun i j=>rehome ιc m (view i j (weight t (σact (g σ).val y)))) =
      wave s v b n σ (fun i j=>rehome ιc m (view i j y)) := by
  funext i j
  rw [hρ]
  change rehome ιc m (view i j (((1+S)^t.1.val:Ender m a b n)
     (((1+W)^t.2.val:Ender m a b n) (σact (ρ σ).val y))))=_
  rw [hs,hv,wave_apply,clip _ _ (S_nil _),map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i₀ _
  rw [map_nsmul,map_nsmul,S_eval,clip _ _ (W_nil _),map_sum,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j₀ _
  rw [map_nsmul,map_nsmul,W_eval]
  exact congrArg ((v σ).choose j₀ • ·) (rehome_act he σ _)

def BoardRow (s v:Γ K→ℕ) (a b n:ℕ) (x:Γ K→Board (m:K) (-1)) : Prop :=
    (∀ (σ : Γ K) i j, (2:ℕ)^a • x σ i j=0) ∧
    (∀ (σ : Γ K) i j, b < i ∨ n < j → x σ i j=0) ∧
    (∀ i j, ReciprocalSums.EllipticCurves.Tower.Loc (fun σ=>x σ i j)) ∧
    (∀ σ τ, x (σ*τ)=x σ+wave s v b n σ (x τ))

theorem stated_row (E:Integral.Entry hm hl u c X Y) (q:B→+Grid h)
    (he:Intertwines ιc ρ) (hρ:∀σ,(g σ).val=(ρ σ).val) (hg:Continuous g)
    {s v:Γ K→ℕ}
    (hs:∀σ,(q (u (g σ)).toAdd).1.val=s σ)
    (hv:∀σ,(q (u (g σ)).toAdd).2.val=v σ)
    (hb:a+(b+1)≤h) (hn:a+(n+1)≤h) :
    BoardRow s v a b n (stated E q ιc g a b n) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro σ i j
    exact (map_nsmul (rehome ιc m) _ _).symm.trans
      ((congrArg (rehome ιc m) ((extract E q a b n (g σ)).property.1 i j)).trans (map_zero _))
  · intro σ i j hij
    exact (congrArg (rehome ιc m)
      ((extract E q a b n (g σ)).property.2 i j hij)).trans (map_zero _)
  · intro i j σ
    have h₁:∀ᶠ τ in 𝓝 σ,extract E q a b n (g τ)=extract E q a b n (g σ):=
      (hg.tendsto σ).eventually
        ((IsLocallyConstant.iff_eventually_eq _).mp (extracted_continuous E q a b n) (g σ))
    filter_upwards [h₁] with τ ht
    unfold stated
    rw [ht]
  intro σ τ
  let t:=q (u (g σ)).toAdd
  have hw:=wave_at he hρ s v σ (extract E q a b n (g τ)) t (hs σ) (hv σ)
  funext i j
  unfold stated
  rw [map_mul,extracted_law E q hb hn,map_add,map_add,Pi.add_apply,Pi.add_apply]
  exact congrArg (rehome ιc m (view i j (extract E q a b n (g σ)))+·)
    (congrFun (congrFun hw i) j)

/-- The two zero conditions cannot be silently inferred from Kummer. -/
theorem BoardRow.strict_iff {s v:Γ K→ℕ} {x:Γ K→Board (m:K) (-1)}
    (H:BoardRow s v a b n x) (I:Set (Γ K)) (F:K→+*ℚ_[2]) :
    x ∈ rows (m:K) (-1) s v I F a b n ↔
      (∀σ∈I,x σ=0) ∧ (∀σ,x (resGal F σ)=0) :=
  ⟨fun hx=>⟨hx.2.2.2.1,hx.2.2.2.2.1⟩,fun hh=>⟨H.1,H.2.1,H.2.2.1,hh.1,hh.2,H.2.2.2⟩⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Clocks

/-! Unramified at all places in the actual complement, before taking the
dual and without assuming any division point is itself two-primary.
The torsion vector is the difference, not the division point. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Clocks
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Artin ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative Filter
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.EllipticCurves.Good ReciprocalSums.DescentCohomology.Wires WeierstrassCurve NumberField Ideal
open ReciprocalSums.OnePlace
open scoped Classical Pointwise ReciprocalSums.EllipticCurves.Center.System Topology

variable {k p a r : ℕ} {m ε : ℚ} {g : GI} {U : Finset ℕ}

private theorem diff_specializes {L : Type} [Field L] {ρ : ZI →+* L} {u : L}
    (s : Sample k ε m) [Fact p.Prime] [CharP L p]
    (hx : Sp ρ (ι ℚ m) u) (hd₀ : (E (ι ℚ m)).Δ≠0) (hd₁ : (E u).Δ≠0)
    (hi : Inertia ρ g) (P : Geom m)
    (hP : (2:ℕ)^a • (act m g P-P)=0) : act m g P-P=0 := by
  obtain ⟨f,hf⟩ := ReciprocalSums.EllipticCurves.Good.specialization (ℓ:=p) hx hd₀ hd₁ (ReciprocalSums.Shear.sample_frame s).half
  apply (exact_two hx hd₀ hd₁ hf).inj_tors a
  · exact hP
  rw [map_sub,inertia_eq hf hi,sub_self]


/- Same specialization as ReciprocalSums.DescentCohomology.Geometry.at_odd; only the difference
need be annihilated by a power of 2. -/
theorem difference_at_odd (s : Sample k ε m) [Fact p.Prime]
    (hp : ¬p∣2) (ho : ¬p∣bad m) (hg : AtInertia p g)
    (P : Geom m) (hP : (2:ℕ)^a • (act m g P-P)=0) : act m g P-P=0 := by
  obtain ⟨Q,hQ,hc,hg⟩ := hg
  let L := FractionRing (ZI ⧸ Q)
  let : CharP L p := IsFractionRing.charP (ZI ⧸ Q) p
  let ρ := (algebraMap (ZI ⧸ Q) L).comp (Ideal.Quotient.mk Q)
  have hi : Inertia ρ g := fun x => congrArg (algebraMap (ZI ⧸ Q) L) (hg x)
  have h₂ : (2:L)≠0 := by simpa using mt (CharP.cast_eq_zero_iff L p 2).mp hp
  have hb : (bad m:L)≠0 := mt (CharP.cast_eq_zero_iff L p _).mp ho
  obtain ⟨_,hl,he⟩ := numerator s
  rw [bad,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hl.le] at hb
  obtain ⟨h,hne⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨hd,hn⟩ := mul_ne_zero_iff.mp h
  let u := (m.num.natAbs:L)/m.den
  have hu : u≠0 := div_ne_zero hn hd
  have hu' : 1-u≠0 := by
    refine sub_ne_zero.mpr fun h => hne (sub_eq_zero.mpr ?_)
    exact (one_mul _).symm.trans ((div_eq_iff hd).mp h.symm).symm
  have hx : Sp ρ (ι ℚ m) u := by
    exact ⟨m.num.natAbs,m.den,by rw [map_natCast];exact hd,
      by rw [map_natCast,map_natCast];exact he.symm,by rw [map_natCast,map_natCast];exact (mul_div_cancel₀ _ hd).symm⟩
  have hd₀ : (E (ι ℚ m)).Δ≠0 := delta_ne
    ((map_ne_zero_iff (ι ℚ) (ι ℚ).injective).mpr s.gates.1.ne')
    ((map_ne_one_iff (ι ℚ) (ι ℚ).injective).mpr s.gates.2.1.ne)
  have hd₁ : (E u).Δ≠0 := by
    rw [discriminant,show (16:L)=2^4 by norm_num]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ hu))
      (pow_ne_zero _ hu')
  exact diff_specializes (p:=p) s hx hd₀ hd₁ hi P hP

variable {K:IntermediateField ℚ AA} {ρ:Γ K→*K.fixingSubgroup} {σ:Γ K}

theorem off_difference (s:Sample k ε m) (hU:divisors (bad m) ⊆ U)
    (ht:σ∈outside ρ r U) (P:Geom m)
    (hP:(2:ℕ)^a • (act m (ρ σ).val P-P)=0) :
    act m (ρ σ).val P-P=0 := by
  rcases outside_prime ht with h|⟨p,hp,h₂,hpS,hpI⟩
  · rw [h,act_one,sub_self]
  let : Fact p.Prime := ⟨hp⟩
  have hb : ¬p ∣ bad m := by
    intro h
    exact hpS (hU (Finset.mem_erase.mpr ⟨fun e => h₂ (dvd_of_eq e),
      Nat.mem_primeFactors.mpr ⟨hp,h,bad_ne s⟩⟩))
  exact difference_at_odd s h₂ hb hpI P hP

variable {χ:Quad ℚ} {B J:Type} [AddCommGroup B] [Fintype B] [Fintype J]
    {u:cutGroup χ→*Multiplicative B} {c:J→B} {X:J→Geom m} {Y:Geom m}
    {α:AA ≃ₐ[K] Ω K} {g':Γ K→*cutGroup χ} {hm:m≠0} {hl:m≠1} {b n h:ℕ}

theorem off_row (s:Sample k ε m) (hU:divisors (bad m) ⊆ U)
    (ht:σ∈outside ρ r U) (E:Integral.Entry hm hl u c X Y)
    (hh:(g' σ).val=(ρ σ).val) (hu:u (g' σ)=1) (a:ℕ) (v:B) :
    row hm hl u c X a (g' σ) v=0 := by
  have hk:(2:ℕ)^a • row hm hl u c X a (g' σ) v=0:=E.1 a _ _
  let Y':=fun i:B=>Integral.halves (ReciprocalSums.Selmer.geometric_half hm hl) (Integral.pile c X i) a
  have he:row hm hl u c X a (g' σ) v=act m (ρ σ).val (Y' v)-Y' v:=by
    unfold row Integral.cob
    rw [hu,show (1:Multiplicative B).toAdd=(0:B) from rfl,sub_zero,hh]
    rfl
  rw [he] at hk ⊢
  exact off_difference s hU ht (Y' v) hk

theorem off_board (s:Sample k ε m) (hU:divisors (bad m) ⊆ U)
    (ht:σ∈outside ρ r U) (E:Integral.Entry hm hl u c X Y)
    (hh:(g' σ).val=(ρ σ).val) (hu:u (g' σ)=1)
    (q:B→+Grid h) (α:AA ≃ₐ[K] Ω K) (a b n:ℕ) :
    stated E q α g' a b n σ=0 := by
  have ht':row hm hl u c X a (g' σ)=0:=funext (off_row s hU ht E hh hu a)
  funext i j
  change rehome α m (view i j (extract E q a b n (g' σ)))=0
  by_cases hi:i≤b ∧ j≤n
  · have he:=pulse_value hm hl b n q (row hm hl u c X a (g' σ)) (E.1 a _) i j hi.1 hi.2
    refine (congrArg (rehome α m) he).trans ?_
    simp [ht',Integral.pile]
  have hc:view i j (extract E q a b n (g' σ))=0:=
    (extract E q a b n (g' σ)).property.2 i j (by omega)
  rw [hc,map_zero]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Clocks
