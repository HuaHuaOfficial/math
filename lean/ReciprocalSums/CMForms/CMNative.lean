import ReciprocalSums.CMForms.CMDepth

/-! The actual orientation of the old cyclic cover is
   H → (H ∩ ker π)/N. The order of j's is not reversed in the
   resulting model. We keep the scale in order to iterate. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open AxisPair Tate Velu ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {r n N q k:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {H:AddSubgroup A}
  {ιc:AA→+*ℂ} {M:Model} {m:ℚ} {L D:PeriodPair} {T S:Tables ιc N}
  {c:ℂ} {χ:Quad ℚ}

def Grid (o:Oriented A F) (H:AddSubgroup A) (c:ℂ) (L:PeriodPair) : Prop :=
  ∀z:ℂ,z∈L.lattice ↔ ∃x∈H,c*z=o.i x

structure Native (o:Oriented A F) (π:A→+*ZMod N) (T:Tables ιc N)
    (c:ℂ) (H:AddSubgroup A) : Prop where
  nz : c≠0
  top : Grid o H c T.src
  bot : Grid o (level π H) ((N:ℂ)*c) T.tgt
  index : ∃k:ℕ,0<k ∧ ∀x:A,(k:A)*x∈H

theorem Grid.real (h:Grid o H c L) (hc:c≠0) :
    (H.map o.i.toAddMonoidHom)=scale c L.lattice.toAddSubgroup := by
  apply AddSubgroup.ext
  intro z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨o.i x/c,(h _).mpr ⟨x,hx,mul_div_cancel₀ _ hc⟩,mul_div_cancel₀ _ hc⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he⟩ := (h _).mp hx
  exact ⟨y,hy,he.symm⟩

variable [NeZero N]

theorem Native.plot (h:Native o π T c H) :
    dualJ (point π o H)=ιc ∘ js T := by
  have hn : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  change ![(cusp (H.map o.i.toAddMonoidHom))⁻¹,
    (cusp ((level π H).map o.i.toAddMonoidHom))⁻¹] = _
  rw [h.top.real h.nz,h.bot.real (mul_ne_zero hn h.nz),cusp_scale _ h.nz,
    cusp_scale _ (mul_ne_zero hn h.nz),←jr_cusp T.top,←jr_cusp T.bot,
    map_inv₀,map_inv₀,inv_inv,inv_inv]
  funext i
  fin_cases i <;> rfl

theorem Native.pin (h:Native o π T c H) :
    liftJ ιc (point π o H)=js T := by
  funext i
  rw [liftJ,Function.comp_apply,h.plot]
  exact Function.leftInverse_invFun ιc.injective _

theorem Native.actual (h:Native o π T c H) (M:Model) (m:ℚ) :
    AxisPair.read ιc M m (point π o H)=image M m T := by
  rw [AxisPair.read,h.pin,image]

theorem Native.depth (h:Native o π T c H) (hN:1<N) {e:A→+*ℤ_[2]}
    (D:Fibre e o n) {I:Ideal A} (hi:Clean I 2) {u:U n}
    (hh:H=D.orbit I u) : Depth o n T.src := by
  subst H
  obtain ⟨C,_⟩ := oriented_chart T hN
  refine Depth.seed D hi u (inv_ne_zero h.nz) ?_ (z:=C.z) ⟨C.w,C.nw,fun x=>C.mem x⟩
  intro x
  rw [h.top]
  refine exists_congr fun t=>and_congr_right fun _=>?_
  constructor
  · intro he
    rw [←he,inv_mul_cancel_left₀ h.nz]
  · intro he
    rw [he,mul_inv_cancel_left₀ h.nz]

theorem scaled_good (h:WP.Good L) {v:ℂ} (hv:v≠0) :
    WP.Good (pull L v hv) := by
  intro a b m
  have e := pull_iff L hv
  have m' : WP.Mark L (v*a) (v*b) := by
    refine ⟨(e a).not.mpr m.na,?_,(e b).not.mpr m.nb,?_,?_⟩
    · rw [←mul_add];exact (e _).mpr m.ta
    · rw [←mul_add];exact (e _).mpr m.tb
    rw [←mul_sub];exact (e _).not.mpr m.sep
  rw [←WP.similar_lam hv e m m']
  exact h m'

theorem dual_cover {y w:A}
    (hL:Grid o H 1 L) (hD:Grid o (level π H) N D)
    (hH:Runs H y w) (hK:Runs (level π H) ((N:A)*y) w)
    (hor:0<AxisPair.det (o.i y) (o.i w)) :
    Nonempty (Cover L D (ZMod N)) := by
  have hn : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let f (i:ℤ) := (i:ℂ)*o.i w/(N:ℂ)
  have hf (i:ℤ) : f i∈L.lattice ↔ (i:ZMod N)=0 := by
    rw [hL,one_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨x,hx,he⟩
      obtain ⟨s,t,rfl⟩ := (hH x).mp hx
      have ha : ((N*s:ℤ):A)*y+((N*t-i:ℤ):A)*w=0 := by
        apply o.inj
        simp only [map_mul,map_intCast,map_add,map_zero]
        unfold f at he
        apply (div_eq_iff hn).mp at he
        rw [map_add,map_mul,map_mul,map_intCast,map_intCast] at he
        push_cast
        linear_combination -he
      exact ⟨t,(sub_eq_zero.mp (AxisPair.independent hor ha).2).symm⟩
    rintro ⟨t,rfl⟩
    refine ⟨(t:A)*w,(hH _).mpr ⟨0,t,by simp⟩,?_⟩
    unfold f
    rw [map_mul,map_intCast,Int.cast_mul,Int.cast_natCast]
    field_simp
  have he (x:ℂ) (hx:x∈L.lattice) : x∈D.lattice := by
    obtain ⟨t,ht,heq⟩ := (hL x).mp hx
    rw [one_mul] at heq
    refine (hD x).mpr ⟨(N:A)*t,⟨?_,?_⟩,?_⟩
    · rw [←nsmul_eq_mul];exact H.nsmul_mem ht _
    · change π ((N:A)*t)=0
      rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul]
    rw [map_mul,map_natCast,heq]
  refine ⟨⟨fun i=>f i.val,?_,fun _=>he _,?_,?_,?_,?_⟩⟩
  · simp [f]
  · intro i
    refine (hD _).mpr ⟨(i.val:A)*w,(hK _).mpr ⟨0,i.val,by simp⟩,?_⟩
    unfold f
    simp only [Int.cast_natCast,map_mul,map_natCast]
    field_simp
  · intro i j
    let b := (i.val:ℤ)+(j.val:ℤ)-((i+j).val:ℤ)
    have hi : f b ∈ L.lattice := (hf b).mpr (by simp [b])
    convert hi using 1
    dsimp [f,b]
    push_cast
    ring
  · intro i hi
    simpa using (hf i.val).mp hi
  · intro z hz
    obtain ⟨x,hx,heq⟩ := (hD _).mp hz
    obtain ⟨s,t,rfl⟩ := (hK x).mp hx
    rw [map_add,map_mul,map_intCast,map_mul,map_natCast,map_mul,map_intCast] at heq
    refine ⟨(t:ZMod N),?_⟩
    have h₀ := (hf (t-((t:ZMod N).val:ℤ))).mpr (by simp)
    have ha : o.i ((s:A)*y)∈L.lattice :=
      (hL _).mpr ⟨(s:A)*y,(hH _).mpr ⟨s,0,by simp⟩,one_mul _⟩
    convert L.lattice.add_mem ha h₀ using 1
    rw [map_mul,map_intCast]
    dsimp [f]
    push_cast
    field_simp
    linear_combination heq

variable [Fact r.Prime] [IsDedekindDomain A] [CharZero A]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
  [Ring.HasFiniteQuotients A]

theorem seed (o:Oriented A F) (δ:DyadicAt r π)
    (ho:r%8=7) (hd:2∣N) (hf:Fans π) (ιc:AA→+*ℂ)
    (D:Fibre δ.e o (n+1)) (R:Reps A N q) (j:Disk A (n+1)) :
    ∃T:Tables ιc N,Native o π T 1 (D.orbit (R.rep j.1).val j.2) ∧
      Depth o (n+1) T.src ∧ js T=liftJ ιc (D.genuine π R j) := by
  let I := R.rep j.1
  let H := D.orbit I.val j.2
  have hi : Clean I.val N := R.hN j.1
  obtain ⟨y,v,hf'⟩ := fits D (J:=I) ho hd hi hf j.2
  obtain ⟨⟨L,hL,gL⟩,⟨P,hP,gP⟩,_⟩ :=
    Lambda.pair I δ ho (NeZero.pos N) hd D hi j.2
  have hn : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let Q := pull L (N:ℂ) hn
  have hQ : Grid o (level π H) N Q := by
    intro z
    unfold Q
    rw [←pull_iff,hL]
    constructor
    · rintro ⟨x,hx,hx'⟩
      exact ⟨x,hx,hx'.symm⟩
    · rintro ⟨x,hx,hx'⟩
      exact ⟨x,hx,hx'.symm⟩
  have hP' : Grid o H 1 P := by
    intro z
    rw [one_mul,hP]
    constructor
    · rintro ⟨x,hx,hx'⟩
      exact ⟨x,hx,hx'.symm⟩
    · rintro ⟨x,hx,hx'⟩
      exact ⟨x,hx,hx'.symm⟩
  obtain ⟨C⟩ := dual_cover hP' hQ hf'.H hf'.L hf'.pos
  obtain ⟨X⟩ := ReciprocalSums.ComplexMultiplication.Analytic.realize ιc (WP.standard P) (gP (WP.standard P))
  obtain ⟨Y⟩ := ReciprocalSums.ComplexMultiplication.Analytic.realize ιc (WP.standard Q)
    (scaled_good gL hn (WP.standard Q))
  let T:Tables ιc N := ⟨P,Q,X,Y,C⟩
  have h : Native o π T 1 H := by
    refine ⟨one_ne_zero,hP',?_,2^(n+1+2)*Ideal.absNorm I.val,?_,?_⟩
    · rw [mul_one];exact hQ
    · exact Nat.mul_pos (by positivity) (Ideal.absNorm_pos_of_nonZeroDivisors I)
    intro x
    rw [Nat.cast_mul,mul_assoc]
    exact D.conductor_mem (I.val.mul_mem_right x (Ideal.absNorm_mem I.val)) j.2
  exact ⟨T,h,h.depth (Nat.le_of_dvd (NeZero.pos N) hd) D (hi.smaller hd) rfl,h.pin.symm⟩

theorem Native.abel (h:Native o π T c H) (δ:DyadicAt r π) (ho:r%8=7)
    (hχ:Cuts (-(r:ℚ)) χ) (M:Model) (m:ℚ) : AbelianAt χ (image M m T) := by
  obtain ⟨L,a,b,hL,⟨B⟩⟩ := principal_frame o δ ho ιc
  obtain ⟨k,hk,hk'⟩ := h.index
  have hr : Odd r := Nat.odd_iff.mpr (by omega)
  have ha (x:A) : ((N*k:ℕ):A)*x∈level π H := by
    rw [Nat.cast_mul,mul_assoc]
    constructor
    · rw [←nsmul_eq_mul];exact H.nsmul_mem (hk' x) _
    change π ((N:A)*((k:A)*x))=0
    rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul]
  rw [←h.actual]
  intro w hw
  refine fixed_value M m ?_
  funext i
  fin_cases i
  · exact subgroup_j hL B hr hχ hk hk' w hw
  exact subgroup_j hL B hr hχ (Nat.mul_pos (NeZero.pos N) hk) ha w hw

theorem Native.square (h:Native o π T c H) (δ:DyadicAt r π) (ho:r%8=7)
    (hχ:Cuts (-(r:ℚ)) χ) (M:Model) (m:ℚ) {γ:Γ ℚ} (hg:χ γ= -1) :
    act m (γ^2) (image M m T)=image M m T := by
  obtain ⟨k,hk,hk'⟩ := h.index
  rw [←h.actual]
  exact Ray.square_read o δ ho hχ ιc M m hk hk' hg

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
