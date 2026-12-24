module precharge_proof(input clk,load,step,input [3:0] phase_draw,input [1:0] hold_draw);
 // W=4, K=3, J=16, B=8. Arbitrary reloads, invalid hold codes, stalls.
 wire [1:0] code;wire warm,fault;
 precharge_controller #(.W(4),.K(3)) dut(clk,load,step,phase_draw,hold_draw,code,warm,fault);
 reg ever=0;reg [3:0] target,ticks_ref;reg [1:0] held_ref;reg [5:0] total;
 always @* begin
  if(ever)begin
   assert(fault==(held_ref==3));
   if(fault)begin assert(!warm);assert(code==0);end
   else begin
    assert(warm==(ticks_ref!=0));assert(code<3);
    if(!warm)begin assert(total==target);assert(code==held_ref);end
   end
  end
 end
 always @(posedge clk)begin
  if(load) begin ever<=1;target<=phase_draw;ticks_ref<=8;held_ref<=hold_draw;total<=0;end
  else if(ever && step && ticks_ref!=0 && held_ref!=3)begin
    ticks_ref<=ticks_ref-1;total<=total+code;
  end
 end
endmodule
