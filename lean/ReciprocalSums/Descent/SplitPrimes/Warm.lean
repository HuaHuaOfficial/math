import ReciprocalSums.Descent.SplitPrimes.Artin

/-! Finite simultaneous Kummer classes at a signed tame angle.
The companion slot is the actual target of the isogeny; its pullback
at augmentation costs exactly multiplication by two. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Clocks
open ReciprocalSums.DescentCohomology.Artin ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative Filter
open scoped Classical ReciprocalSums.EllipticCurves.Center.System Topology

variable {m:ℚ} {a b n h:ℕ} {χ:Quad ℚ}
    {B J:Type} [AddCommGroup B] [Fintype B] [Fintype J]
    {u:cutGroup χ→*Multiplicative B} {c:J→B} {X:J→Geom m} {Y:Geom m}

theorem killed (q:B→+Grid h) (Z:B→Geom m)
    (hZ:∀t,(2:ℕ)^a • Z t=0) (s:Grid h) :
    (2:ℕ)^a • Integral.pile q Z s=0 := by
  rw [Integral.pile,Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro i _
  split_ifs
  · exact hZ i
  exact smul_zero _

theorem commute (q:B→+Grid h) (X Y Z:B→Geom m) (σ:Γ ℚ) (v:B)
    (he:∀t,Z t=X t+actHom m σ (Y (t-v))) (s:Grid h) :
    Integral.pile q Z s=Integral.pile q X s+
      actHom m σ (Integral.pile q Y (s-q v)) := by
  unfold Integral.pile
  rw [map_sum]
  conv_rhs => rhs; rw [←Equiv.sum_comp (Equiv.subRight v)]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (Equiv.subRight v) i=i-v from rfl]
  by_cases h₀:q i=s
  · have h₁:q (i-v)=s-q v:=by rw [map_sub q,h₀]
    simp only [ite_eq_left h₀,ite_eq_left h₁]
    exact he i
  have h₁:q (i-v)≠s-q v:=fun h'=>h₀ (sub_left_inj.mp ((map_sub q i v).symm.trans h'))
  simp only [ite_eq_right h₀,ite_eq_right h₁,map_zero,zero_add]

def pulse (hm:m≠0) (hl:m≠1) (b n:ℕ)
    (q:B→+Grid h) (Z:B→Geom m) (hZ:∀t,(2:ℕ)^a • Z t=0) : Carrier m a b n :=
  projectRow hm hl b n (Integral.pile q Z) (killed q Z hZ)


theorem point_value (hm:m≠0) (hl:m≠1) (b n:ℕ)
    (Z:Geom m) (hZ:(2:ℕ)^a • Z=0)
    (t:Grid h) (i j:ℕ) (hi:i≤b) (hj:j≤n) :
    view i j (weight t (spike hm hl b n Z hZ))=
      t.1.val.choose (b-i) • t.2.val.choose (n-j) • link hm hl Z := by
  let v:=spike hm hl b n Z hZ
  change view i j (((1+S)^t.1.val:Ender m a b n) (((1+W)^t.2.val:Ender m a b n) v))=_
  rw [clip (S:Ender m a b n) (((1+W)^t.2.val:Ender m a b n) v) (S_nil _) t.1.val,map_sum]
  rw [Finset.sum_eq_single_of_mem (b-i) (Finset.mem_range.mpr (by omega))]
  · rw [map_nsmul,S_eval,clip W v (W_nil v) t.2.val,map_sum]
    rw [Finset.sum_eq_single_of_mem (n-j) (Finset.mem_range.mpr (by omega))]
    · rw [map_nsmul,W_eval,Nat.add_sub_of_le hi,Nat.add_sub_of_le hj]
      have he:view b n v=link hm hl Z:=by
        change (if b=b ∧ n=n then link hm hl Z else 0)=_
        simp
      rw [he]
    intro u _ hu
    rw [map_nsmul,W_eval]
    have he:view (i+(b-i)) (j+u) v=0:=by
      change (if i+(b-i)=b ∧ j+u=n then link hm hl Z else 0)=_
      exact ite_eq_right (by omega)
    rw [he,smul_zero]
  intro u _ hu
  rw [map_nsmul,S_eval,clip W v (W_nil v) t.2.val,map_sum]
  have he:(∑ k ∈ Finset.range (n+1),
      view (i+u) j (t.2.val.choose k • (W^k:Ender m a b n) v))=0:=by
    refine Finset.sum_eq_zero fun k _=>?_
    rw [map_nsmul,W_eval]
    have hh:view (i+u) (j+k) v=0:=by
      change (if i+u=b ∧ j+k=n then link hm hl Z else 0)=_
      exact ite_eq_right (by omega)
    rw [hh,smul_zero]
  rw [he,smul_zero]

theorem pulse_value (hm:m≠0) (hl:m≠1) (b n:ℕ)
    (q:B→+Grid h) (Z:B→Geom m) (hZ:∀t,(2:ℕ)^a • Z t=0)
    (i j:ℕ) (hi:i≤b) (hj:j≤n) :
    view i j (pulse hm hl b n q Z hZ)=
      ∑t:Grid h,t.1.val.choose (b-i) • t.2.val.choose (n-j) •
        link hm hl (Integral.pile q Z t) := by
  rw [pulse,projectRow,map_sum]
  exact Finset.sum_congr rfl (fun t _=>point_value hm hl b n _ _ t i j hi hj)

theorem pulse_constant (hm:m≠0) (hl:m≠1) (b n:ℕ)
    (q:B→+Grid h) (Z:B→Geom m) (hZ:∀t,(2:ℕ)^a • Z t=0) :
    view b n (pulse hm hl b n q Z hZ)=link hm hl (∑t,Z t) := by
  rw [pulse,constant,Integral.pile_sum]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Clocks


/-! Integral projections from one fixed sample. Simultaneously change
all three finite precisions, keeping the same points and the same
choice of division tower. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Clocks
open ReciprocalSums.DescentCohomology.Artin ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative Filter
open scoped Classical ReciprocalSums.EllipticCurves.Center.System Topology

variable {m:ℚ} {a b n h:ℕ} {χ:Quad ℚ}
    {B J:Type} [AddCommGroup B] [Fintype B] [Fintype J]
    {u:cutGroup χ→*Multiplicative B} {c:J→B} {X:J→Geom m} {Y:Geom m}


theorem move_pile (q:B→+Grid h) (Z Z':B→Geom m)
    (d:ℕ) (hc:∀i,(2:ℕ)^d • Z' i=Z i) (s:Grid h) :
    (2:ℕ)^d • Integral.pile q Z' s=Integral.pile q Z s := by
  unfold Integral.pile
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  split_ifs
  · exact hc i
  exact smul_zero _

theorem lower (hm:m≠0) (hl:m≠1) (b n:ℕ)
    (q:B→+Grid h) (Z Z':B→Geom m) (d t u:ℕ)
    (hZ:∀s,(2:ℕ)^a • Z s=0) (hZ':∀s,(2:ℕ)^(a+d) • Z' s=0)
    (hc:∀s,(2:ℕ)^d • Z' s=Z s)
    (i j:ℕ) :
    (2:ℕ)^d • view (i+t) (j+u) (pulse hm hl (b+t) (n+u) q Z' hZ')=
      view i j (pulse hm hl b n q Z hZ) := by
  by_cases hi:i≤b ∧ j≤n
  · rw [pulse_value _ _ _ _ _ _ _ _ _ (by omega) (by omega),
      pulse_value _ _ _ _ _ _ _ _ _ hi.1 hi.2,Nat.add_sub_add_right,Nat.add_sub_add_right,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _=>?_
    rw [smul_comm,smul_comm ((2:ℕ)^d),←map_nsmul,move_pile q Z Z' d hc s]
  rw [show view (i+t) (j+u) (pulse hm hl (b+t) (n+u) q Z' hZ')=0
        from (pulse hm hl (b+t) (n+u) q Z' hZ').property.2 _ _ (by omega),
      show view i j (pulse hm hl b n q Z hZ)=0
        from (pulse hm hl b n q Z hZ).property.2 _ _ (by omega),smul_zero]

variable {hm:m≠0} {hl:m≠1}

def row (hm:m≠0) (hl:m≠1) (u:cutGroup χ→*Multiplicative B)
    (c:J→B) (X:J→Geom m) (a:ℕ) (σ:cutGroup χ) : B→Geom m :=
  Integral.cob (ordinary m) u (fun s=>Integral.halves (ReciprocalSums.Selmer.geometric_half hm hl)
    (Integral.pile c X s) a) σ

def extract (E:Integral.Entry hm hl u c X Y) (q:B→+Grid h)
    (a b n:ℕ) (σ:cutGroup χ) : Carrier m a b n :=
  pulse hm hl b n q (row hm hl u c X a σ) (E.1 a σ)

theorem slide (E:Integral.Entry hm hl u c X Y) (q:B→+Grid h)
    (a b n d t v:ℕ) (σ:cutGroup χ) (i j:ℕ) :
    (2:ℕ)^d • view (i+t) (j+v) (extract E q (a+d) (b+t) (n+v) σ) =
      view i j (extract E q a b n σ) := by
  apply lower hm hl b n q _ _ d t v _ _
  intro s
  induction d with
  | zero=>simp
  | succ d ih=>
    rw [pow_succ,mul_smul,←Nat.add_assoc]
    exact (congrArg (((2:ℕ)^d) • ·)
      (show (2:ℕ) • row hm hl u c X (a+d+1) σ s=row hm hl u c X (a+d) σ s
        from E.2.1 (a+d) σ s)).trans ih

theorem extracted_law (E:Integral.Entry hm hl u c X Y) (q:B→+Grid h)
    (hb:a+(b+1)≤h) (hn:a+(n+1)≤h) (σ τ:cutGroup χ) :
    extract E q a b n (σ*τ)=extract E q a b n σ+
     weight (q (u σ).toAdd) (σact σ.val (extract E q a b n τ)) := by
  unfold extract pulse
  apply translate hm hl hb hn
  apply commute
  intro s
  rw [add_comm]
  exact E.2.2.2.1 a σ τ s

theorem extracted_continuous (E:Integral.Entry hm hl u c X Y) (q:B→+Grid h)
    (a b n:ℕ) : IsLocallyConstant (extract E q a b n) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have hz:∀ᶠ τ in 𝓝 σ,∀s,row hm hl u c X a τ s=row hm hl u c X a σ s := by
    rw [eventually_all]
    intro s
    exact (IsLocallyConstant.iff_eventually_eq _).mp (E.2.2.1 a s) σ
  filter_upwards [hz] with τ ht
  exact (show ∀(u v:B→Geom m) (hu:∀i,(2:ℕ)^a • u i=0) (hv:∀i,(2:ℕ)^a • v i=0),
        u=v→pulse hm hl b n q u hu=pulse hm hl b n q v hv
      from by rintro u v hu hv rfl;rfl) _ _ (E.1 a τ) (E.1 a σ) (funext ht)

theorem extracted_constant (E:Integral.Entry hm hl u c X Y) (q:B→+Grid h)
    (a b n:ℕ) {x:(ordinary m).HSel χ} (hx:(ordinary m).HLevel χ Y a x) :
    ∃f:(ordinary m).hcycles χ,(ordinary m).hcls χ f=x ∧
      ∀σ:cutGroup χ,view b n (extract E q a b n σ)=link hm hl (f.val σ.val) := by
  obtain ⟨f,hf,hf'⟩:=E.augmented a hx
  refine ⟨f,hf',fun σ=>?_⟩
  rw [hf σ]
  exact pulse_constant hm hl b n q (row hm hl u c X a σ) (E.1 a σ)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Clocks
