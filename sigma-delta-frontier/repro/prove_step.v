// Exhaustive combinational invariants at W=6. No assertions about analog circuitry.
module prove_step(input [5:0] x,v,input signed [6:0] d);
 wire valid,one;wire [5:0] vn;wire signed [7:0] corrected;
 static_step #(6) st(x,v,d,valid,one,vn,corrected);
 wire signed [12:0] xx=$signed({1'b0,x}),vv=$signed({1'b0,v}),dd=d,
                    nn=$signed({1'b0,vn}),yy=corrected;
 wire signed [12:0] payload=xx+dd;
 always @* begin
   assert(valid==((payload>=0)&&(payload<64)));
   if(valid && d>=-16 && d<=16) begin
     assert((vv+payload)==(nn+(one?64:0)));
     assert(yy+(dd<<<1)==(one?64:-64));
   end
   if(!valid) begin assert(vn==v);assert(!one);assert(yy==0);end
 end
endmodule
