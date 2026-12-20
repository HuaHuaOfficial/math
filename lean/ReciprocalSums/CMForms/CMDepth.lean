import ReciprocalSums.CMForms.CMDetour
import ReciprocalSums.CMForms.CMSquare

/-! Stability by the order at the exact dyadic conductor
persists uniformly through all odd isogenies. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 990000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open UpperHalfPlane ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good Velu
open AxisPair Tate ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Frame ReciprocalSums.ComplexMultiplication.Norm
open Filter QSeries ReciprocalSums.EllipticCurves.TateImage
open scoped Classical nonZeroDivisors MatrixGroups
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
variable {A:Type} [CommRing A] {p q N n r:ℕ} {F:Form r N} {o:Oriented A F}
  {L D:PeriodPair} {z:ℍ} {H:AddSubgroup A}

def On (o:Oriented A F) (L:PeriodPair) (d:ℕ) : Prop :=
  ∀ (x:A),∀t∈L.lattice,(d:ℂ)*o.i x*t∈L.lattice

structure Depth (o:Oriented A F) (n:ℕ) (L:PeriodPair) : Prop where
  someD : ∃d:ℕ, 0<d ∧ On o L d
  lower : ∀d:ℕ, On o L d → 2^(n+2)∣d

theorem Depth.advance (h:Depth o n L) {d:ℕ} (hd:Odd d)
    (hl:L.lattice≤D.lattice) (hm:∀ t∈D.lattice,d • (t:ℂ)∈L.lattice) : Depth o n D := by
  constructor
  · obtain ⟨s,hs,hw⟩ := h.someD
    refine ⟨s*d,Nat.mul_pos hs hd.pos,fun x t ht=>?_⟩
    have hh := hl (hw x _ (hm t ht))
    rw [nsmul_eq_mul] at hh
    rw [Nat.cast_mul,show (s:ℂ)*d*o.i x*t=s*o.i x*(d*t) by ring]
    exact hh
  · intro s hs
    have hs' : On o L (d*s) := by
      intro x t ht
      have hh := hm _ (hs x t (hl ht))
      rwa [nsmul_eq_mul,←mul_assoc,←mul_assoc,←Nat.cast_mul] at hh
    have hc : (2^(n+2) : ℕ).Coprime d := (Nat.coprime_two_left.mpr hd).pow_left _
    exact hc.dvd_of_dvd_mul_left (h.lower _ hs')

def Matches (L:PeriodPair) (z:ℍ) : Prop :=
  ∃w:ℂ,w≠0 ∧ ∀x:ℂ,x∈L.lattice ↔ ∃i j:ℤ,x=w*(i*(z:ℂ)+j)

theorem Matches.translate (h:Matches L z) (γ:SL(2,ℤ)) : Matches L (γ•z) := by
  obtain ⟨w,hw,h⟩ := h
  let a := γ 0 0
  let b := γ 0 1
  let c := γ 1 0
  let d := γ 1 1
  let θ := (c:ℂ)*z+d
  have he : ((γ•z:ℍ):ℂ)=((a:ℂ)*z+b)/θ := by
    rw [coe_specialLinearGroup_apply γ z]
    simp [a,b,c,d,θ]
  have hn : θ≠0 := by
    intro hh
    rw [hh,div_zero] at he
    exact (γ•z:ℍ).ne_zero he
  have had : a*d-b*c=1 := by
    have hm := γ.property
    rw [Matrix.det_fin_two] at hm
    exact hm
  have had' : (a:ℂ)*d-(b:ℂ)*c=1 := by exact_mod_cast had
  have hu (i j : ℤ) :
      w*θ*(i*((γ•z:ℍ):ℂ)+j)=w*(((i*a+j*c:ℤ):ℂ)*z+((i*b+j*d:ℤ):ℂ)) := by
    rw [he]
    push_cast
    field_simp
    unfold θ
    ring
  refine ⟨w*θ,mul_ne_zero hw hn,fun x => ?_⟩
  rw [h]
  constructor
  · rintro ⟨i,j,rfl⟩
    refine ⟨i*d-j*c,j*a-i*b,?_⟩
    rw [hu]
    push_cast
    linear_combination -w*((i:ℂ)*z+j)*had'
  · rintro ⟨i,j,rfl⟩
    exact ⟨i*a+j*c,i*b+j*d,hu i j⟩

theorem Matches.on (h:Matches L z) (d:ℕ) :
    Stabilizes o z d ↔ On o L d := by
  obtain ⟨w,hw,h⟩ := h
  constructor
  · intro hs x t ht
    obtain ⟨i,j,rfl⟩ := (h t).mp ht
    obtain ⟨a,b,hb⟩ := hs x i j
    exact (h _).mpr ⟨a,b,by rw [←hb];ring⟩
  · intro hs x i j
    obtain ⟨a,b,he⟩ := (h _).mp (hs x _ ((h _).mpr ⟨i,j,rfl⟩))
    exact ⟨a,b,mul_left_cancel₀ hw (by rw [←he];ring)⟩

theorem Depth.avoid (o:Oriented A F) (S:Finset ℍ) :
    ∃b:ℕ,∀{n:ℕ}, b≤n → ∀ {L:PeriodPair} {z:ℍ},Depth o n L→Matches L z→
      ∀γ:SL(2,ℤ),γ•z∉S := by
  let a (x:ℍ) := sInf {d:ℕ | 0<d ∧ Stabilizes o x d}
  refine ⟨S.sup a,?_⟩
  intro n hn L z h hz γ hγ
  have hh := hz.translate γ
  have hne:Set.Nonempty {d:ℕ | 0<d ∧ Stabilizes o (γ•z) d} := by
    obtain ⟨s,hs,hw⟩ := h.someD
    exact ⟨s,hs,(hh.on _).mpr hw⟩
  have ha:0<a (γ•z) ∧ Stabilizes o (γ•z) (a (γ•z)) := Nat.sInf_mem hne
  have hu : 2^(n+2)≤n := (Nat.le_of_dvd ha.1
    (h.lower _ ((hh.on _).mp ha.2))).trans ((Finset.le_sup hγ).trans hn)
  have := (n+2).lt_two_pow_self
  omega

/- The full source period lattice, without assuming its
   preservation by O, has lower conductor 2^(n+2). -/
theorem Depth.seed {e:A→+*ℤ_[2]} (D:Fibre e o n) {I:Ideal A}
    (hi:Clean I 2) (u:U n) {c:ℂ} (hc:c≠0)
    (he:∀x:ℂ,x∈L.lattice ↔ ∃t∈D.orbit I u,x=c*o.i t) {z:ℍ}
    (hz:Matches L z) : Depth o n L := by
  have hh : Shape o (D.orbit I u) z := by
    obtain ⟨w,hw,h⟩ := hz
    refine ⟨w/c,div_ne_zero hw hc,fun x=>?_⟩
    have hx : x∈(D.orbit I u).map o.i.toAddMonoidHom ↔ c*x∈L.lattice := by
      rw [he]
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨t,ht,rfl⟩
      · rintro ⟨t,ht,heq⟩
        exact ⟨t,ht,(mul_left_cancel₀ hc heq).symm⟩
    rw [hx,h]
    refine exists_congr fun i=>exists_congr fun j=>?_
    rw [div_mul_eq_mul_div,eq_div_iff hc,mul_comm x c]
  have hf (d:ℕ) : On o L d ↔ 2^(n+2)∣d :=
    (hz.on d).symm.trans (conductor hi hh d)
  exact ⟨⟨2^(n+2),by positivity,(hf _).mpr dvd_rfl⟩,fun d=> (hf d).mp⟩

variable {ιc:AA→+*ℂ} {T S:Tables ιc N} {M:Model}
  {m:ℚ} {b:ℕ→ℤ} {V:ℂ→+Points (m:ℂ)} {c:ℂ} {hN:1<N}

theorem Depth.through (h:Depth o n L) [Fact q.Prime] (hq:2<q)
    (C:Cover L D (ZMod q)) : Depth o n D := by
  have h₀ := old_cover (q:=q+1) C hq (Nat.not_dvd_of_pos_of_lt (show 0<q by omega) (Nat.lt_succ_self q))
  obtain ⟨hl,d,ho,_,ht⟩ := h₀
  exact h.advance ho hl (fun t h=>ht ⟨t,h⟩)

theorem Depth.edge [Fact q.Prime] (h:Depth o n T.src)
    (hq:2<q) (e:Edge q T S) : Depth o n S.src :=
  h.through hq e.cover

theorem Depth.raise [Fact p.Prime] (h:Depth o n T.src)
    (hp:2<p) (hn:¬p∣N) (l:Option (ZMod p)) :
    Depth o n (raised T hp hn l).src :=
  h.through hp (T.top.coverRay l)

def Fully (o:Oriented A F) (n:ℕ) (M:Model) (m:ℚ) (ιc:AA→+*ℂ) : Prop :=
  ∀ T:Tables ιc N,Depth o n T.src→Regular M m T

theorem regular_tail (o:Oriented A F) (ιc:AA→+*ℂ)
    (he:Param M m hN b V c) (hd:(E (ι ℚ m)).Δ≠0)
    (hhigh:∀ᶠ z:ℍ in atImInfty,chart M N z 2≠0) :
    ∃K:ℕ,∀n≥K,Fully o n M m ιc := by
  obtain ⟨B,hB⟩ := chart_finite M hN hhigh
  obtain ⟨a,ha⟩ := Depth.avoid o B
  refine ⟨a,?_⟩
  intro n hn T h
  obtain ⟨C,hC⟩ := oriented_chart T hN
  have hz : Matches T.src C.z := ⟨C.w,C.nw,fun x => C.mem x⟩
  have hs : ιc ∘ js T=bothJ hN C.z := by
    refine shaped hN C.z C.w C.nw ?_ hC
    intro x
    simpa only [Nat.cast_one,div_one] using! C.mem x
  refine smooth_proj hd (param_eq he T) ⟨2,?_⟩
  intro h₀
  have hx : chart M N C.z 2=0 := by
    rw [chart_val M hN C.z,←hs,←coords_map,Function.comp_apply,h₀,map_zero]
  obtain ⟨γ,hγ⟩ := hB _ hx
  exact ha hn h hz γ hγ

theorem Fully.window [Fact p.Prime] (hf:Fully o n M m ιc) (ht:Depth o n T.src)
    (hp:2<p) (hn:¬p∣N) : Window M m T hp hn :=
  ⟨hf _ ht,fun i=>hf _ (ht.raise hp hn i),
    fun i j=>hf _ ((ht.raise hp hn i).raise hp hn j)⟩

/-! A nonzero correction uniform over every auxiliary
  odd edge, with both its actual inertia orbit and Frobenius comparison. -/
open ReciprocalSums.EllipticCurves.CM ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.TameLine ReciprocalSums.EllipticCurves.Derivative

variable {k:Type} [Field k] {ρ:ZI→+*k} {χ:Quad ℚ}
    {σ:inertiaOver χ ρ}

theorem Edge.trace [Fact q.Prime] (E':Edge q T S) (h:Depth o n T.src)
    (hF:Fully o n M m ιc) (hq:2<q) (hn:¬q∣N) (hg:JOrbit T hq hn σ)
    (he:Param M m hN b V c) (hb:Allow N b) (d:ℤ) :
    move m (σ.val^(q+1)) (d • image M m S)=d • image M m S ∧
    orbitTrace σ.val (q+1) (d • image M m S)=pointTrace m q • (d • image M m T) := by
  obtain ⟨l,hl⟩ := E'.reindex hq hn hN
  have hx : image M m S=image M m (raised T hq hn l) := by rw [image,image,hl]
  have hr : ∀i,Regular M m (raised T hq hn i) := fun i=>hF _ (h.raise hq hn i)
  obtain ⟨hm,hs⟩ := cyclic_sum M hq hn hg hr l
  rw [geometric hq hn he hb (hF _ h) hr] at hs
  rw [hx,map_zsmul,hm]
  refine ⟨rfl,?_⟩
  rw [←smul_comm d (pointTrace m q),←hs]
  unfold orbitTrace
  simp only [map_zsmul,Finset.smul_sum]

def Uniform (o:Oriented A F) (ιc:AA→+*ℂ) (M:Model) (m:ℚ)
    (d:ℤ) (n B:ℕ) : Prop :=
  ∀q:ℕ, [Fact q.Prime] → B<q → ¬q∣N → ¬IsSquare (-(r:ZMod q)) →
    ∀(k:Type) [Field k] [IsAlgClosed k] [CharP k q]
      (ρ:ZI→+*k) (γ:Γ ℚ) (f:Geom m→+ReciprocalSums.EllipticCurves.Good.fiber m q k),
    (E (muBar m q)).Δ≠0 → Reduction m q ρ γ f →
    ∀{χ:Quad ℚ} (σ:inertiaOver χ ρ), Universal q (q+1) σ →
      ∀T S:Tables ιc N,Depth o n T.src → Original q ρ F.w T → Edge q T S →
        move m (σ.val^(q+1)) (d • image M m S)=d • image M m S ∧
        orbitTrace σ.val (q+1) (d • image M m S)=pointTrace m q • (d • image M m T) ∧
        f (d • image M m S)=ReciprocalSums.EllipticCurves.Inert.frob k (muBar m q) (f (d • image M m T))

theorem uniform [NeZero N] (he:Param M m hN b V c) (hb:Allow N b) (hd:(E (ι ℚ m)).Δ≠0)
    (hhigh:∀ᶠ z:ℍ in atImInfty,chart M N z 2≠0) :
    ∃d:ℤ,d≠0 ∧ ∀ιc:AA→+*ℂ,∃B:ℕ,∀{r:ℕ} {F:Form r N} (o:Oriented A F),∃K:ℕ,
      ∀n≥K,Fully o n M m ιc ∧ Uniform o ιc M m d n B := by
  obtain ⟨p,hp,hp₃,hnp,hp₂,hs⟩ := shield M hN hhigh
  letI : Fact p.Prime := ⟨hp⟩
  have hp' : 2<p := by omega
  refine ⟨loss m p,loss_ne m hp₃,fun ιc=>?_⟩
  obtain ⟨B,hB⟩ := hs ιc
  refine ⟨max (max B p) m.den,?_⟩
  intro r F o
  obtain ⟨K,hK⟩ := regular_tail o ιc he hd hhigh
  refine ⟨K,fun n hn=>⟨hK n hn,?_⟩⟩
  intro q hq' hqB hnq hi k _ _ _ ρ γ f hf red χ σ hσ T S ht ho H
  have hq : 2<q := by omega
  have hc : ¬p∣q := by
    intro e
    have := (Nat.prime_dvd_prime_iff_eq hp hq'.out).mp e
    omega
  have hj := (j_pair (f:=F) hq hnq hi hσ ho.top ho.bot ho.src ho.tgt).1
  obtain ⟨hv,ht'⟩ := H.trace ht (hK n hn) hq hnq hj he hb (loss m p)
  refine ⟨hv,ht',ho.detour H hi hσ hp' hnp hc hq hnq he hb hd (by omega)
    hf red hB (by omega) ?_ ?_⟩
  · exact (hK n hn).window ht hp' hnp
  · exact (hK n hn).window (ht.edge hq H) hp' hnp

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
